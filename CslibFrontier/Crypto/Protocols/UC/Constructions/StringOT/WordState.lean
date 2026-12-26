/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Ports
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT.WordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT and Reply-Bound Certificates for `stringOTHybrid`

Certifies the dynamic-SID `fot Bool`-hybrid bit-OT-to-string-OT protocol `stringOTHybrid len`
(`UC.Constructions.StringOT.Protocol`) in this library's static-corruption, two-party, pull-based
word-port UC model (`UC.WordInterface`, `UC.PPT`, `UC.PPT.DynamicMultiSessionWrap`). No equivalence
with interactive Turing machine UC [Canetti2020] is claimed.

* **Shared-ciphertext state codec:** `recvCipher` is encoded as `recvMode : Option (Option
  StringOTCipher)` (`none`, `some none` when equal to `sentCipher`, `some (some c)` otherwise), so
  `deliverCipher` grows the encoded state by `≤ 2` bits, `readCipher` never expands `recvMode`, and
  `corruptCipher c` grows it by `O(|c|)` without an alternate wrapper protocol.
* **Non-adaptive `mapM` rewriting:** `sendBitOTLoop`, `chooseBitOTLoop`, and `pollBitOTLoop` factor
  through `(List.range N).mapM` and are certified once via `IsOraclePPTOn.mapMWith`.
* **Main results:** `stringOTHybrid_isReplyBounded` (under `Cslib.PolynomiallyBounded len`) and
  `stringOTHybrid_isPPT` (under `ComputableInPolyTime len encUnary encUnary`), plugging directly
  into `DynHybridProtocol.IsPPT.absorbDynHybrid`.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987].
* [C. Crépeau, *Equivalence between Two Flavours of Oblivious Transfers*][Crepeau1988].
* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability Cslib.BitString

private noncomputable abbrev bitOTDynPort :
    WordPort (DynSessionCall ℕ 2 (OTInput Bool)) (Option (OTOutput Bool)) :=
  WordPort.dynParty Decoder.nat fotBoolPartyPort

private noncomputable abbrev bitOTDynIface : WordInterface BitOTDynSpec :=
  WordInterface.net bitOTDynPort

private noncomputable abbrev lowerOT {α : Type} (lim : ℕ) (m : ProbOracleComp BitOTDynSpec α) :=
  ProbOracleComp.lowerWith bitOTDynIface lim m

private abbrev PartyOut : Type := Option (OTOutput (List Bool)) × StringOTState
private abbrev NetOut : Type := StringOTNetR × StringOTState
private noncomputable abbrev encPollList : List (Option (OTOutput Bool)) ↪ List Bool :=
  encList fotBoolPartyPort.reply

/-! ### Support, sampling, and shared-ciphertext state codec -/

private theorem mem_lowerWith_sample_iff {ι α : Type} {I : ι → Type} (iI : WordInterface I)
    {lim : ℕ} {m : ProbComp α} {a : α} :
    a ∈ OracleComp.support (ProbOracleComp.lowerWith iI lim (ProbOracleComp.sample m)) ↔
      a ∈ m.eval.support := by
  rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample]

private theorem polyBounded_secParam_of {α : Type} {f : α → ℕ} {g : α → PPTParam 2}
    (hg : PolyBounded f fun a => (encPPTParam 2 (g a)).length) :
    PolyBounded f fun a => (g a).secParam := hg.mono fun a => by enc_len [encPPTParam_apply]

private theorem step_bound_pure {α : Type} {lim : ℕ} {a b : α}
    (h : b ∈ OracleComp.support (lowerOT lim (pure a))) : b = a :=
  WordInterface.eq_of_mem_lowerWith_pure h

private theorem step_bound_bind {α β : Type} {lim : ℕ} {m : ProbOracleComp BitOTDynSpec α}
    {f : α → ProbOracleComp BitOTDynSpec β} {b : β}
    (h : b ∈ OracleComp.support (lowerOT lim (m >>= f))) :
    ∃ a ∈ OracleComp.support (lowerOT lim m),
      b ∈ OracleComp.support (lowerOT lim (f a)) := by
  rw [lowerOT, ProbOracleComp.lowerWith_bind] at h; exact OracleComp.mem_supportWith_bind_iff.mp h

private theorem lowerWith_map {α β : Type} (lim : ℕ) (f : α → β)
    (m : ProbOracleComp BitOTDynSpec α) : lowerOT lim (f <$> m) = f <$> lowerOT lim m :=
  ProbOracleComp.simulate_map _ _ _

private structure StringOTRaw : Type where
  msgs : Option (OTMessages (List Bool))
  masks : Option (List Bool × List Bool)
  sentCipher : Option StringOTCipher
  choice : Option Bool
  recvMode : Option (Option StringOTCipher)
  aborted : Bool

private dec_structure encStringOTRaw stringOTRawDecoder : StringOTRaw where
  msgs : (Decoder.option otBitsMsgsDecoder),
  masks : (Decoder.option (Decoder.bits.pair Decoder.bits)),
  sentCipher : (Decoder.option stringOTCipherDecoder),
  choice : (Decoder.option Decoder.bool),
  recvMode : (Decoder.option (Decoder.option stringOTCipherDecoder)),
  aborted : Decoder.bool

private def cipherEq (a b : StringOTCipher) : Bool :=
  a.seed0 == b.seed0 && a.seed1 == b.seed1 && a.ct0 == b.ct0 && a.ct1 == b.ct1

private theorem cipherEq_iff (a b : StringOTCipher) : cipherEq a b = true ↔ a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  simp only [cipherEq, Bool.and_eq_true, beq_iff_eq, StringOTCipher.mk.injEq, and_assoc]

private def encodeRecvMode (sent recv : Option StringOTCipher) : Option (Option StringOTCipher) :=
  match recv with
  | none => none
  | some c =>
    match sent with
    | some sc => if cipherEq sc c then some none else some (some c)
    | none => some (some c)

private def decodeRecvMode (sent : Option StringOTCipher)
    (mode : Option (Option StringOTCipher)) : Option StringOTCipher :=
  match mode with
  | none => none
  | some none => sent
  | some (some c) => some c

private theorem decodeRecvMode_encode :
    ∀ sent recv, decodeRecvMode sent (encodeRecvMode sent recv) = recv
  | _, none | none, some _ => rfl
  | some sc, some c => by
    dsimp only [encodeRecvMode]
    by_cases h : cipherEq sc c = true
    · rw [ite_eq_left h, decodeRecvMode, (cipherEq_iff sc c).mp h]
    · rw [ite_eq_right h, decodeRecvMode]

private def encodeStringOT (s : StringOTState) : StringOTRaw :=
  ⟨s.sender.msgs, s.sender.masks, s.sender.sentCipher, s.receiver.choice,
    encodeRecvMode s.sender.sentCipher s.receiver.recvCipher, s.receiver.aborted⟩

private def decodeStringOT (r : StringOTRaw) : StringOTState :=
  ⟨⟨r.msgs, r.masks, r.sentCipher⟩,
    ⟨r.choice, decodeRecvMode r.sentCipher r.recvMode, r.aborted⟩⟩

private theorem decodeStringOT_encode (s : StringOTState) :
    decodeStringOT (encodeStringOT s) = s := by
  rcases s with ⟨⟨m, k, sc⟩, ⟨ch, rc, ab⟩⟩
  simp only [encodeStringOT, decodeStringOT, decodeRecvMode_encode]

private def stringOTCodec : WordCodec StringOTState where
  enc := ⟨fun s => encStringOTRaw (encodeStringOT s), fun _ _ h => by
    have := congrArg decodeStringOT (encStringOTRaw.injective h)
    rwa [decodeStringOT_encode, decodeStringOT_encode] at this⟩
  decode w := decodeStringOT (stringOTRawDecoder.decode w)
  decode_enc s := by
    change decodeStringOT (stringOTRawDecoder.decode (encStringOTRaw (encodeStringOT s))) = s
    rw [stringOTRawDecoder.decode_enc, decodeStringOT_encode]

private theorem length_stringOTCodec (s : StringOTState) : (stringOTCodec.enc s).length =
      2 * (encSilentOption encOTBitsMsgs s.sender.msgs).length +
      2 * (encSilentOption (encProd encBits encBits) s.sender.masks).length +
      2 * (encSilentOption encStringOTCipher s.sender.sentCipher).length +
      2 * (encSilentOption encBool s.receiver.choice).length +
      2 * (encSilentOption (encSilentOption encStringOTCipher)
        (encodeRecvMode s.sender.sentCipher s.receiver.recvCipher)).length + 6 := by
  change (encStringOTRaw (encodeStringOT s)).length = _
  enc_len [encStringOTRaw_apply, encodeStringOT]

private noncomputable abbrev encPartyOut : PartyOut ↪ List Bool :=
  encProd fotFixedLenPartyPort.reply stringOTCodec.enc

private noncomputable abbrev encNetOut : NetOut ↪ List Bool :=
  encProd stringOTNetPort.reply stringOTCodec.enc

/-! ### Combined per-step reply and encoded-state growth bounds -/

private abbrev netReplyBound (len : ℕ → ℕ) (κ : ℕ) : ℕ :=
  4 * (len κ * stringOTHashInput len κ) + 3 * len κ + 5

private abbrev partyStepOK (len : ℕ → ℕ) (p : PPTParam 2) (s : StringOTState) (x : PartyOut) :
    Prop := (fotFixedLenPartyPort.reply x.1).length ≤ len p.secParam + 2 ∧
    (stringOTCodec.enc x.2).length ≤ (stringOTCodec.enc s).length +
      (6 * len p.secParam + 6 * stringOTCount len p.secParam + 8)

private abbrev netStepOK (len : ℕ → ℕ) (p : PPTParam 2) (q : StringOTNetQ) (s : StringOTState)
    (x : NetOut) : Prop := (stringOTNetPort.reply x.1).length ≤ netReplyBound len p.secParam ∧
    (stringOTCodec.enc x.2).length ≤ (stringOTCodec.enc s).length +
      (8 * (len p.secParam * stringOTHashInput len p.secParam) + 6 * len p.secParam +
        2 * (stringOTNetPort.query q).length + 8)

private theorem length_encodeRecvMode_some_le_none (c : StringOTCipher)
    (r : Option StringOTCipher) :
    (encSilentOption (encSilentOption encStringOTCipher) (encodeRecvMode (some c) r)).length ≤
      (encSilentOption (encSilentOption encStringOTCipher) (encodeRecvMode none r)).length := by
  rcases r with _ | c'
  · exact le_rfl
  · dsimp only [encodeRecvMode]; split_ifs <;> enc_len

private theorem length_encodeRecvMode_some_le (sc : Option StringOTCipher) (c : StringOTCipher) :
    (encSilentOption (encSilentOption encStringOTCipher) (encodeRecvMode sc (some c))).length ≤
      (encStringOTCipher c).length + 2 := by
  rcases sc with _ | _
  · dsimp only [encodeRecvMode]; enc_len
  · dsimp only [encodeRecvMode]
    split_ifs
    · change (1 : ℕ) ≤ _; omega
    · enc_len

private theorem partyStepOK_const {len : ℕ → ℕ} {p : PPTParam 2} {s : StringOTState} {x : PartyOut}
    {r : Option (OTOutput (List Bool))} (hx : x = (r, s))
    (hr : (fotFixedLenPartyPort.reply r).length ≤ 1) : partyStepOK len p s x :=
  hx ▸ ⟨hr.trans (by omega), Nat.le_add_right _ _⟩

private theorem netStepOK_of {len : ℕ → ℕ} {p : PPTParam 2} {q : StringOTNetQ}
    {s s' : StringOTState}
    {x : NetOut} {r : StringOTNetR} (hx : x = (r, s')) (hr : (stringOTNetPort.reply r).length ≤ 1)
    (hs : (stringOTCodec.enc s').length ≤
      (stringOTCodec.enc s).length + 2 * (stringOTNetPort.query q).length + 4) :
    netStepOK len p q s x := hx ▸ ⟨by dsimp only [netReplyBound]; omega, by dsimp only; omega⟩

private theorem step_bound_send (len : ℕ → ℕ) (p : PPTParam 2) (msgs : OTMessages (List Bool))
    (s : StringOTState) {x : PartyOut}
    (hx : x ∈ OracleComp.support (lowerOT p.replyBound (do
      let r0 ← ProbOracleComp.sample (uniformBits (stringOTCount len p.secParam))
      let r1 ← ProbOracleComp.sample (uniformBits (stringOTCount len p.secParam))
      sendBitOTLoop r0 r1 (stringOTCount len p.secParam)
      return (none, { s with sender := { s.sender with
        msgs := some (fitOTMessages (len p.secParam) msgs), masks := some (r0, r1) } })))) :
    partyStepOK len p s x := by
  simp only [lowerOT, ProbOracleComp.lowerWith_bind, OracleComp.mem_supportWith_bind_iff] at hx
  obtain ⟨r0, h0, r1, h1, _, -, hret⟩ := hx
  obtain rfl := step_bound_pure hret
  rw [mem_lowerWith_sample_iff, eval_uniformBits, mem_support_uniformList_iff] at h0 h1
  refine ⟨by rw [length_fotFixedLenPartyPort_reply]; exact Nat.zero_le _, ?_⟩
  have hf := length_encOTBitsMsgs (fitOTMessages (len p.secParam) msgs)
  rw [length_fitOTMessages_m₀, length_fitOTMessages_m₁] at hf
  rw [length_stringOTCodec, length_stringOTCodec]; dsimp only; enc_len [hf, h0, h1]

private theorem step_bound_query (len : ℕ → ℕ) (p : PPTParam 2) (s : StringOTState) {x : PartyOut}
    (hx : x ∈ OracleComp.support (lowerOT p.replyBound
      (if s.receiver.aborted = true then pure (some .aborted, s)
       else do
         match ← pollBitOTLoop (stringOTCount len p.secParam) with
         | .aborted => return (some .aborted, s)
         | .pending => return (none, s)
         | .ready bits =>
           match s.receiver.choice, s.receiver.recvCipher with
           | some b, some c => return (some (.delivered (maskMsg b (len p.secParam)
               (stringOTHashInput len p.secParam) (c.ct b) (c.seed b) bits)), s)
           | _, _ => return (none, s)))) : partyStepOK len p s x := by
  have hn : (fotFixedLenPartyPort.reply none).length ≤ 1 := by
    rw [length_fotFixedLenPartyPort_reply]; exact Nat.zero_le 1
  have ha1 : (fotFixedLenPartyPort.reply (some .aborted)).length ≤ 1 :=
    (length_fotFixedLenPartyPort_reply (some .aborted)).le
  rcases s with ⟨snd, ⟨ch, rc, ab⟩⟩; dsimp only at hx
  cases ab
  · rw [ite_eq_right Bool.false_ne_true] at hx
    obtain ⟨r, -, hr⟩ := step_bound_bind hx
    cases r with
    | aborted => exact partyStepOK_const (step_bound_pure hr) ha1
    | pending => exact partyStepOK_const (step_bound_pure hr) hn
    | ready bits =>
      rcases ch with _ | b <;> rcases rc with _ | c <;>
        try exact partyStepOK_const (step_bound_pure hr) hn
      obtain rfl := step_bound_pure hr
      have hd := length_fotFixedLenPartyPort_reply (some (.delivered
        (maskMsg b (len p.secParam) (stringOTHashInput len p.secParam) (c.ct b) (c.seed b) bits)))
      dsimp only at hd ⊢; rw [length_maskMsg] at hd; exact ⟨hd.le, Nat.le_add_right _ _⟩
  · rw [ite_eq_left rfl] at hx; exact partyStepOK_const (step_bound_pure hx) ha1

private theorem step_bound_party (len : ℕ → ℕ) (p : PPTParam 2)
    (q : Fin 2 × OTInput (List Bool)) (s : StringOTState) {x : PartyOut}
    (hx : x ∈ OracleComp.support (lowerOT p.replyBound
      (((stringOTHybrid len p.secParam p.corrupted).handle (.inl q)).run s))) :
    partyStepOK len p s x := by
  have hn : (fotFixedLenPartyPort.reply none).length ≤ 1 := by
    rw [length_fotFixedLenPartyPort_reply]; exact Nat.zero_le 1
  rcases q with ⟨i, inp⟩
  change x ∈ OracleComp.support (lowerOT p.replyBound _) at hx
  dsimp only [stringOTHybrid, StateT.run] at hx
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte] at hx
    by_cases h0 : (0 : Fin 2) ∈ p.corrupted
    · rw [ite_eq_left h0] at hx; exact partyStepOK_const (step_bound_pure hx) hn
    · rw [ite_eq_right h0] at hx
      rcases inp with msgs | _ | _ <;> try exact partyStepOK_const (step_bound_pure hx) hn
      rcases s with ⟨⟨_ | _, mk, sc⟩, recv⟩ <;> dsimp only at hx
      · exact step_bound_send len p msgs ⟨⟨none, mk, sc⟩, recv⟩ hx
      · exact partyStepOK_const (step_bound_pure hx) hn
  · simp only [hi, ↓reduceIte] at hx
    by_cases h1 : (1 : Fin 2) ∈ p.corrupted
    · rw [ite_eq_left h1] at hx; exact partyStepOK_const (step_bound_pure hx) hn
    · rw [ite_eq_right h1] at hx
      cases inp with
      | send _ => exact partyStepOK_const (step_bound_pure hx) hn
      | query => exact step_bound_query len p s hx
      | choose b =>
        dsimp only at hx
        by_cases hc : s.receiver.choice.isNone = true
        · rw [ite_eq_left hc] at hx
          obtain ⟨_, -, hret⟩ := step_bound_bind hx; obtain rfl := step_bound_pure hret
          refine ⟨by rw [length_fotFixedLenPartyPort_reply]; exact Nat.zero_le _, ?_⟩
          rw [length_stringOTCodec, length_stringOTCodec]; dsimp only
          have hb : (encSilentOption encBool (some b)).length = 2 := by cases b <;> rfl
          omega
        · rw [ite_eq_right hc] at hx; exact partyStepOK_const (step_bound_pure hx) hn

private theorem step_bound_readCipher (len : ℕ → ℕ) (p : PPTParam 2) (msgs : OTMessages (List Bool))
    (r0 r1 : List Bool) (recv : StringOTReceiverState) {x : NetOut}
    (hx : x ∈ OracleComp.support (lowerOT p.replyBound (do
      let l := len p.secParam; let M := stringOTHashInput len p.secParam
      let s0 ← ProbOracleComp.sample (uniformBits (l * M))
      let s1 ← ProbOracleComp.sample (uniformBits (l * M))
      let c : StringOTCipher := ⟨s0, s1, maskMsg false l M msgs.m₀ s0 r0,
        maskMsg true l M msgs.m₁ s1 r1⟩ return (.cipher (some c),
        { sender := { msgs := some msgs, masks := some (r0, r1), sentCipher := some c }
          receiver := recv })))) :
    netStepOK len p .readCipher
      { sender := { msgs := some msgs, masks := some (r0, r1), sentCipher := none }
        receiver := recv } x := by
  simp only [lowerOT, ProbOracleComp.lowerWith_bind, OracleComp.mem_supportWith_bind_iff] at hx
  obtain ⟨s0, h0, s1, h1, hret⟩ := hx
  obtain rfl := step_bound_pure hret
  rw [mem_lowerWith_sample_iff, eval_uniformBits, mem_support_uniformList_iff] at h0 h1
  let c : StringOTCipher := ⟨s0, s1,
    maskMsg false (len p.secParam) (stringOTHashInput len p.secParam) msgs.m₀ s0 r0,
    maskMsg true (len p.secParam) (stringOTHashInput len p.secParam) msgs.m₁ s1 r1⟩
  have hc : (encStringOTCipher c).length =
      4 * (len p.secParam * stringOTHashInput len p.secParam) + 3 * len p.secParam + 3 := by
    rw [length_encStringOTCipher]; dsimp only [c]
    rw [h0, h1, length_maskMsg, length_maskMsg]; omega
  refine ⟨by change (stringOTNetPort.reply (.cipher (some c))).length ≤ _
             rw [length_stringOTNetPort_reply]; dsimp only [netReplyBound]; omega, ?_⟩
  have hrm := length_encodeRecvMode_some_le_none c recv.recvCipher
  change (stringOTCodec.enc ⟨⟨some msgs, some (r0, r1), some c⟩, recv⟩).length ≤ _
  rw [length_stringOTCodec, length_stringOTCodec]; dsimp only
  have hopt : (encSilentOption encStringOTCipher (some c)).length =
      (encStringOTCipher c).length + 1 := rfl
  have hopt0 : (encSilentOption encStringOTCipher none).length = 0 := rfl
  omega

private theorem step_bound_net_abort (len : ℕ → ℕ) (p : PPTParam 2) (s : StringOTState)
    {x : NetOut} (hack : (stringOTNetPort.reply .ack).length ≤ 1)
    (hx : x ∈ OracleComp.support (lowerOT p.replyBound
      (((stringOTHybrid len p.secParam p.corrupted).handle (.inr .abort)).run s))) :
    netStepOK len p .abort s x := by
  have hab : (stringOTCodec.enc { s with receiver := { s.receiver with aborted := true } }).length
      = (stringOTCodec.enc s).length := by rw [length_stringOTCodec, length_stringOTCodec]
  change x ∈ OracleComp.support (lowerOT p.replyBound _) at hx
  dsimp only [stringOTHybrid, StateT.run] at hx
  by_cases h : (decide ((1 : Fin 2) ∈ p.corrupted) || s.receiver.aborted) = true
  · rw [ite_eq_left h] at hx; exact netStepOK_of (step_bound_pure hx) hack (by omega)
  · rw [ite_eq_right h] at hx
    by_cases h2 : (s.receiver.choice.isSome && s.receiver.recvCipher.isSome) = true
    · rw [ite_eq_left h2] at hx
      obtain ⟨r, -, hr⟩ := step_bound_bind hx
      cases r <;> exact netStepOK_of (step_bound_pure hr) hack (by (try rw [hab]); omega)
    · rw [ite_eq_right h2] at hx; exact netStepOK_of (step_bound_pure hx) hack (by rw [hab]; omega)

private theorem step_bound_net (len : ℕ → ℕ) (p : PPTParam 2) (q : StringOTNetQ)
    (s : StringOTState) {x : NetOut} (hx : x ∈ OracleComp.support (lowerOT p.replyBound
      (((stringOTHybrid len p.secParam p.corrupted).handle (.inr q)).run s))) :
    netStepOK len p q s x := by
  have hack : (stringOTNetPort.reply .ack).length ≤ 1 := by
    rw [length_stringOTNetPort_reply]; exact Nat.zero_le 1
  change x ∈ OracleComp.support (lowerOT p.replyBound _) at hx
  dsimp only [stringOTHybrid, StateT.run] at hx
  cases q with
  | readCipher =>
    have hcn : (stringOTNetPort.reply (.cipher none)).length ≤ 1 := by
      rw [length_stringOTNetPort_reply]
    rcases s with ⟨⟨_ | msgs, _ | ⟨r0, r1⟩, _ | c⟩, recv⟩ <;> dsimp only at hx <;>
      by_cases h0 : (0 : Fin 2) ∈ p.corrupted <;> simp only [h0, ↓reduceIte, Bool.true_or,
        Bool.false_or, Option.isSome_none, Option.isSome_some, decide_true, decide_false] at hx
    all_goals try exact netStepOK_of (step_bound_pure hx) hcn (by omega)
    exact step_bound_readCipher len p msgs r0 r1 recv hx
  | deliverCipher =>
    rcases s with ⟨⟨ms, mk, sc⟩, recv⟩; dsimp only at hx
    by_cases h : (decide ((0 : Fin 2) ∉ p.corrupted) && decide ((1 : Fin 2) ∉ p.corrupted) &&
        !recv.aborted && recv.recvCipher.isNone) = true
    · rw [ite_eq_left h] at hx
      cases sc with
      | none => exact netStepOK_of (step_bound_pure hx) hack (by omega)
      | some c =>
        refine netStepOK_of (step_bound_pure hx) hack ?_
        rw [length_stringOTCodec, length_stringOTCodec]; dsimp only
        rw [encodeRecvMode, ite_eq_left ((cipherEq_iff c c).mpr rfl)]
        have : (encSilentOption (encSilentOption encStringOTCipher) (some none)).length = 1 := rfl
        omega
    · rw [ite_eq_right h] at hx; exact netStepOK_of (step_bound_pure hx) hack (by omega)
  | corruptCipher c =>
    dsimp only at hx
    by_cases h : (decide ((0 : Fin 2) ∈ p.corrupted) && decide ((1 : Fin 2) ∉ p.corrupted) &&
        !s.receiver.aborted && s.receiver.recvCipher.isNone) = true
    · rw [ite_eq_left h] at hx
      refine netStepOK_of (step_bound_pure hx) hack ?_
      rw [length_stringOTCodec, length_stringOTCodec]; dsimp only
      have hrm := length_encodeRecvMode_some_le s.sender.sentCipher c
      have hcq := length_encStringOTCipher_le_corruptCipher c; omega
    · rw [ite_eq_right h] at hx; exact netStepOK_of (step_bound_pure hx) hack (by omega)
  | abort => exact step_bound_net_abort len p s hack hx

/-- Global reply-length bound for `stringOTHybrid len` whenever `len` is polynomially bounded:
every exported party reply has length `≤ len κ + 2` and every exported outer network reply has
length `≤ 4 * (len κ * stringOTHashInput len κ) + 3 * len κ + 5`. -/
theorem stringOTHybrid_isReplyBounded {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len) :
    Machine.IsReplyBounded (stringOTHybrid len)
      (WordInterface.net (WordPort.dynParty Decoder.nat fotBoolPartyPort))
      (WordInterface.protocol fotFixedLenPartyPort stringOTNetPort) := by
  have hsec : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (fun p => p.secParam) :=
    polyBounded_secParam_of (show ComputableInPolyTime (fun p : PPTParam 2 => p)
      (encPPTParam 2) (encPPTParam 2) by realize_ppt).polyBounded_length
  have hlenP : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => len p.secParam) := PolyBounded.of_polynomiallyBounded_comp hlen hsec
  refine ⟨fun p => netReplyBound len p.secParam, ?_, fun p q s x hx => ?_⟩
  · dsimp only [netReplyBound, stringOTHashInput]; growth_poly
  · rcases q with qp | qn
    · exact (step_bound_party len p qp s hx).1.trans (by dsimp only [netReplyBound]; omega)
    · exact (step_bound_net len p qn s hx).1

/-! ### Polynomial-time helpers for codec, masking, and network queries -/

/-- `stringOTHashInput len` is unary-to-unary computable in polynomial time whenever `len` is. -/
@[fun_prop] theorem computable_stringOTHashInput {α : Type} {ea : α ↪ List Bool}
    {len : ℕ → ℕ} (hlen : ComputableInPolyTime len encUnary encUnary)
    {k : α → ℕ} (hk : ComputableInPolyTime k ea encUnary) :
    ComputableInPolyTime (fun a => stringOTHashInput len (k a)) ea encUnary := by
  realize_ppt [stringOTHashInput]

/-- `stringOTCount len` is unary-to-unary computable in polynomial time whenever `len` is. -/
@[fun_prop] theorem computable_stringOTCount {α : Type} {ea : α ↪ List Bool}
    {len : ℕ → ℕ} (hlen : ComputableInPolyTime len encUnary encUnary)
    {k : α → ℕ} (hk : ComputableInPolyTime k ea encUnary) :
    ComputableInPolyTime (fun a => stringOTCount len (k a)) ea encUnary := by
  realize_ppt [stringOTCount]

@[local fun_prop] private theorem computable_encodeRecvMode {α : Type} {ea : α ↪ List Bool}
    {sent recv : α → Option StringOTCipher}
    (hs : ComputableInPolyTime sent ea (encSilentOption encStringOTCipher))
    (hr : ComputableInPolyTime recv ea (encSilentOption encStringOTCipher)) :
    ComputableInPolyTime (fun a => encodeRecvMode (sent a) (recv a)) ea
      (encSilentOption (encSilentOption encStringOTCipher)) := by
  have h1 : ComputableInPolyTime (fun a =>
      let d : StringOTCipher := ⟨[], [], [], []⟩
      if !(recv a).isSome then (none : Option (Option StringOTCipher))
      else if (sent a).isSome && cipherEq ((sent a).getD d) ((recv a).getD d) then some none
      else some (some ((recv a).getD d)))
      ea (encSilentOption (encSilentOption encStringOTCipher)) := by realize_ppt [cipherEq]
  exact h1.of_enc_eq fun a => congrArg _ <| by rcases recv a with _ | _ <;> cases sent a <;> rfl

@[local fun_prop] private theorem computable_decodeRecvMode {α : Type} {ea : α ↪ List Bool}
    {sent : α → Option StringOTCipher} {mode : α → Option (Option StringOTCipher)}
    (hs : ComputableInPolyTime sent ea (encSilentOption encStringOTCipher))
    (hm : ComputableInPolyTime mode ea (encSilentOption (encSilentOption encStringOTCipher))) :
    ComputableInPolyTime (fun a => decodeRecvMode (sent a) (mode a)) ea
      (encSilentOption encStringOTCipher) := by
  have h1 : ComputableInPolyTime (fun a =>
      if !(mode a).isSome then (none : Option StringOTCipher)
      else if ((mode a).getD none).isSome then (mode a).getD none
      else sent a) ea (encSilentOption encStringOTCipher) := by realize_ppt
  exact h1.of_enc_eq fun a => by rcases mode a with _ | (_ | _) <;> rfl

@[local fun_prop] private theorem computable_encodeStringOT_of_raw :
    ComputableInPolyTime (fun r : StringOTRaw => encodeStringOT (decodeStringOT r))
      encStringOTRaw encStringOTRaw := by realize_ppt [encodeStringOT, decodeStringOT]

@[local fun_prop] private theorem computable_encodeStringOT :
    ComputableInPolyTime encodeStringOT stringOTCodec.enc encStringOTRaw :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[local fun_prop] private theorem computable_stringOT_msgs {α : Type} {ea : α ↪ List Bool}
    {s : α → StringOTState} (hs : ComputableInPolyTime s ea stringOTCodec.enc) :
    ComputableInPolyTime (fun a => (s a).sender.msgs) ea (encSilentOption encOTBitsMsgs) :=
  (show ComputableInPolyTime (fun a => (encodeStringOT (s a)).msgs) ea
    (encSilentOption encOTBitsMsgs) by realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem computable_stringOT_masks {α : Type} {ea : α ↪ List Bool}
    {s : α → StringOTState} (hs : ComputableInPolyTime s ea stringOTCodec.enc) :
    ComputableInPolyTime (fun a => (s a).sender.masks) ea
      (encSilentOption (encProd encBits encBits)) :=
  (show ComputableInPolyTime (fun a => (encodeStringOT (s a)).masks) ea
    (encSilentOption (encProd encBits encBits)) by realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem computable_stringOT_sentCipher {α : Type} {ea : α ↪ List Bool}
    {s : α → StringOTState} (hs : ComputableInPolyTime s ea stringOTCodec.enc) :
    ComputableInPolyTime (fun a => (s a).sender.sentCipher) ea
      (encSilentOption encStringOTCipher) :=
  (show ComputableInPolyTime (fun a => (encodeStringOT (s a)).sentCipher) ea
    (encSilentOption encStringOTCipher) by realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem computable_stringOT_choice {α : Type} {ea : α ↪ List Bool}
    {s : α → StringOTState} (hs : ComputableInPolyTime s ea stringOTCodec.enc) :
    ComputableInPolyTime (fun a => (s a).receiver.choice) ea (encSilentOption encBool) :=
  (show ComputableInPolyTime (fun a => (encodeStringOT (s a)).choice) ea
    (encSilentOption encBool) by realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem computable_stringOT_recvCipher {α : Type} {ea : α ↪ List Bool}
    {s : α → StringOTState} (hs : ComputableInPolyTime s ea stringOTCodec.enc) :
    ComputableInPolyTime (fun a => (s a).receiver.recvCipher) ea
      (encSilentOption encStringOTCipher) :=
  (show ComputableInPolyTime (fun a =>
      let r := encodeStringOT (s a); decodeRecvMode r.sentCipher r.recvMode) ea
    (encSilentOption encStringOTCipher) by realize_ppt).of_enc_eq fun _ =>
    congrArg (encSilentOption encStringOTCipher) (decodeRecvMode_encode _ _).symm

@[local fun_prop] private theorem computable_stringOT_aborted {α : Type} {ea : α ↪ List Bool}
    {s : α → StringOTState} (hs : ComputableInPolyTime s ea stringOTCodec.enc) :
    ComputableInPolyTime (fun a => (s a).receiver.aborted) ea encBool :=
  (show ComputableInPolyTime (fun a => (encodeStringOT (s a)).aborted) ea encBool by
    realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem computable_stringOTState_mk {α : Type} {ea : α ↪ List Bool}
    {msgs : α → Option (OTMessages (List Bool))}
    {masks : α → Option (List Bool × List Bool)}
    {sentCipher : α → Option StringOTCipher} {choice : α → Option Bool}
    {recvCipher : α → Option StringOTCipher} {aborted : α → Bool}
    (hmsgs : ComputableInPolyTime msgs ea (encSilentOption encOTBitsMsgs))
    (hmasks : ComputableInPolyTime masks ea (encSilentOption (encProd encBits encBits)))
    (hsent : ComputableInPolyTime sentCipher ea (encSilentOption encStringOTCipher))
    (hchoice : ComputableInPolyTime choice ea (encSilentOption encBool))
    (hrecv : ComputableInPolyTime recvCipher ea (encSilentOption encStringOTCipher))
    (hab : ComputableInPolyTime aborted ea encBool) :
    ComputableInPolyTime (fun a =>
      ({ sender := ⟨msgs a, masks a, sentCipher a⟩
         receiver := ⟨choice a, recvCipher a, aborted a⟩ } : StringOTState))
      ea stringOTCodec.enc :=
  (show ComputableInPolyTime (fun a =>
      ({ msgs := msgs a, masks := masks a, sentCipher := sentCipher a, choice := choice a,
         recvMode := encodeRecvMode (sentCipher a) (recvCipher a),
         aborted := aborted a } : StringOTRaw)) ea encStringOTRaw by realize_ppt).of_enc_eq
    fun _ => rfl

/-- `StringOTCipher.seed` is computable in polynomial time. -/
@[fun_prop] theorem computable_stringOTCipher_seed {α : Type} {ea : α ↪ List Bool}
    {c : α → StringOTCipher} {b : α → Bool}
    (hc : ComputableInPolyTime c ea encStringOTCipher)
    (hb : ComputableInPolyTime b ea encBool) :
    ComputableInPolyTime (fun a => (c a).seed (b a)) ea encBits := by
  realize_ppt [StringOTCipher.seed]

/-- `StringOTCipher.ct` is computable in polynomial time. -/
@[fun_prop] theorem computable_stringOTCipher_ct {α : Type} {ea : α ↪ List Bool}
    {c : α → StringOTCipher} {b : α → Bool}
    (hc : ComputableInPolyTime c ea encStringOTCipher)
    (hb : ComputableInPolyTime b ea encBool) :
    ComputableInPolyTime (fun a => (c a).ct (b a)) ea encBits := by
  realize_ppt [StringOTCipher.ct]

@[local fun_prop] private theorem computable_some_delivered {α : Type} {ea : α ↪ List Bool}
    {m : α → List Bool} (hm : ComputableInPolyTime m ea encBits) :
    ComputableInPolyTime (fun a => (some (.delivered (m a)) : Option (OTOutput (List Bool))))
      ea fotFixedLenPartyPort.reply :=
  (show ComputableInPolyTime (fun a => (some (some (m a)) : Option (Option (List Bool))))
    ea (encSilentOption (encSilentOption encBits)) by realize_ppt).of_enc_eq fun _ => rfl

/-- `StringOTNetR.cipher` is computable in polynomial time. -/
@[fun_prop] theorem computable_stringOTNetR_cipher {α : Type} {ea : α ↪ List Bool}
    {c : α → Option StringOTCipher}
    (hc : ComputableInPolyTime c ea (encSilentOption encStringOTCipher)) :
    ComputableInPolyTime (fun a => StringOTNetR.cipher (c a)) ea stringOTNetPort.reply :=
  (show ComputableInPolyTime (fun a => (some (c a) : Option (Option StringOTCipher))) ea
    (encSilentOption (encSilentOption encStringOTCipher)) by realize_ppt).of_enc_eq fun _ => rfl

/-- `maskMsg` is computable in polynomial time (unary `l, M`). -/
@[fun_prop] theorem computable_maskMsg {α : Type} {ea : α ↪ List Bool}
    {b : α → Bool} {l M : α → ℕ} {m seed r : α → List Bool}
    (hb : ComputableInPolyTime b ea encBool) (hl : ComputableInPolyTime l ea encUnary)
    (hM : ComputableInPolyTime M ea encUnary) (hm : ComputableInPolyTime m ea encBits)
    (hs : ComputableInPolyTime seed ea encBits) (hr : ComputableInPolyTime r ea encBits) :
    ComputableInPolyTime (fun a => maskMsg (b a) (l a) (M a) (m a) (seed a) (r a)) ea encBits := by
  have hhead : ComputableInPolyTime (fun a => branchHead (b a) (l a) (M a) (r a)) ea encBits := by
    realize_ppt [branchHead]
  have hmid : ComputableInPolyTime (fun a => branchMid (l a) (M a) (r a)) ea encBits := by
    realize_ppt [branchMid]
  have hhash := LinearHash.computableInPolyTime_wordHash hl hs hmid
  realize_ppt [maskMsg, branchMask]

private def stringOTNetQTag (q : StringOTNetQ) : Fin 4 :=
  Sum.elim (fun _ => 0) (fun | none => 1 | some false => 2 | some true => 3) (stringOTNetQEquiv q)

private def stringOTNetQCipher (q : StringOTNetQ) : StringOTCipher :=
  Sum.elim id (fun _ => ⟨[], [], [], []⟩) (stringOTNetQEquiv q)

@[local fun_prop] private theorem computable_stringOTNetQTag :
    ComputableInPolyTime stringOTNetQTag stringOTNetPort.query (encFinEnum (Fin 4)) := by
  let optTag : Option Bool → Fin 4 | none => 1 | some false => 2 | some true => 3
  have hfin : ComputableInPolyTime optTag (encSilentOption encBool) (encFinEnum (Fin 4)) :=
    .of_finite _
  have hsum : ComputableInPolyTime
      (Sum.elim (fun _ : StringOTCipher => (0 : Fin 4)) optTag)
      (encSum encStringOTCipher (encSilentOption encBool)) (encFinEnum (Fin 4)) := by realize_ppt
  exact (hsum.comp (ComputableInPolyTime.of_eq (f := stringOTNetQEquiv) fun _ => rfl)).of_enc_eq
    fun q => by cases q <;> rfl

@[local fun_prop] private theorem computable_stringOTNetQCipher :
    ComputableInPolyTime stringOTNetQCipher stringOTNetPort.query encStringOTCipher :=
  (show ComputableInPolyTime
      (Sum.elim (fun c : StringOTCipher => c) (fun _ : Option Bool => ⟨[], [], [], []⟩))
      (encSum encStringOTCipher (encSilentOption encBool)) encStringOTCipher by realize_ppt).comp
    (ComputableInPolyTime.of_eq (f := stringOTNetQEquiv) fun _ => rfl)

/-! ### Dynamic bit-OT loop lowering and strict oracle-PPT certificates -/

private def queryBitOT (c : DynSessionCall ℕ 2 (OTInput Bool)) :
    ProbOracleComp BitOTDynSpec (Option (OTOutput Bool)) :=
  ProbOracleComp.query (spec := BitOTDynSpec) c

private def rangeQueryLoop (q : ℕ → DynSessionCall ℕ 2 (OTInput Bool)) (k : ℕ) :
    ProbOracleComp BitOTDynSpec (List (Option (OTOutput Bool))) :=
  (List.range k).mapM fun i => queryBitOT (q i)

private theorem rangeQueryLoop_succ (q : ℕ → DynSessionCall ℕ 2 (OTInput Bool)) (k : ℕ) :
    rangeQueryLoop q (k + 1) = do
      let xs ← rangeQueryLoop q k
      let o ← queryBitOT (q k)
      return xs ++ [o] := by
  simp only [rangeQueryLoop, List.range_succ, List.mapM_append, List.mapM_cons, List.mapM_nil,
    bind_pure_comp, Functor.map_map, map_pure]

private theorem lowerWith_mapM {α β : Type} (lim : ℕ) (f : α → ProbOracleComp BitOTDynSpec β)
    (xs : List α) : lowerOT lim (xs.mapM f) =
      xs.mapM fun x => lowerOT lim (f x) := by
  induction xs with
  | nil => simp only [lowerOT, List.mapM_nil, ProbOracleComp.lowerWith_pure]
  | cons x xs ih =>
    simp only [lowerOT, List.mapM_cons, ProbOracleComp.lowerWith_bind,
      ProbOracleComp.lowerWith_pure] at ih ⊢; rw [ih]

private theorem sendBitOTLoop_eq (r0 r1 : List Bool) : ∀ k,
    sendBitOTLoop r0 r1 k = (fun _ => ()) <$> rangeQueryLoop
      (fun i => ⟨i, 0, .send ⟨r0.getD i false, r1.getD i false⟩⟩) k
  | 0 => by simp only [sendBitOTLoop, rangeQueryLoop, List.range_zero, List.mapM_nil, map_pure]
  | k + 1 => by
    rw [sendBitOTLoop, rangeQueryLoop_succ, sendBitOTLoop_eq r0 r1 k]
    simp only [bind_map_left, map_bind, map_pure]; rfl

private theorem chooseBitOTLoop_eq (b : Bool) : ∀ k,
    chooseBitOTLoop b k = (fun _ => ()) <$> rangeQueryLoop (fun i => ⟨i, 1, .choose b⟩) k
  | 0 => by simp only [chooseBitOTLoop, rangeQueryLoop, List.range_zero, List.mapM_nil, map_pure]
  | k + 1 => by
    rw [chooseBitOTLoop, rangeQueryLoop_succ, chooseBitOTLoop_eq b k]
    simp only [bind_map_left, map_bind, map_pure]; rfl

private def isDeliveredBit : Option (OTOutput Bool) → Bool
  | some (.delivered _) => true
  | _ => false

private def deliveredBit : Option (OTOutput Bool) → Bool | some (.delivered b) => b | _ => false

private theorem computable_anyAborted {α : Type} {ea : α ↪ List Bool} :
    ComputableInPolyTime (fun p : α × List (Option (OTOutput Bool)) =>
      p.2.any (fun o => o == some .aborted)) (encProd ea encPollList) encBool := by
  have _ := finite_otOutputBool
  have hAb : ComputableInPolyTime (fun o : Option (OTOutput Bool) => o == some .aborted)
      fotBoolPartyPort.reply encBool := .of_finite _
  exact ComputableInPolyTime.anyWithInput (by realize_ppt [encPollList]) (by realize_ppt)

private theorem computable_allDelivered {α : Type} {ea : α ↪ List Bool} :
    ComputableInPolyTime (fun p : α × List (Option (OTOutput Bool)) => p.2.all isDeliveredBit)
      (encProd ea encPollList) encBool := by
  have _ := finite_otOutputBool
  have hIsD : ComputableInPolyTime isDeliveredBit fotBoolPartyPort.reply encBool := .of_finite _
  exact ComputableInPolyTime.allWithInput (by realize_ppt [encPollList]) (by realize_ppt)

private def pollOfList (outs : List (Option (OTOutput Bool))) : OTPollResult :=
  if outs.any (fun o => o == some .aborted) then .aborted
  else if outs.all isDeliveredBit then .ready (outs.map deliveredBit)
  else .pending

private theorem pollBitOTLoop_eq : ∀ k,
    pollBitOTLoop k = pollOfList <$> rangeQueryLoop (fun i => ⟨i, 1, .query⟩) k
  | 0 => by
    simp only [pollBitOTLoop, rangeQueryLoop, List.range_zero, List.mapM_nil, map_pure, pollOfList,
      List.any_nil, List.all_nil, List.map_nil, Bool.false_eq_true, ↓reduceIte]
  | k + 1 => by
    rw [pollBitOTLoop, rangeQueryLoop_succ, pollBitOTLoop_eq k]
    simp only [bind_map_left, map_bind, map_pure]
    refine congrArg (Bind.bind _) (funext fun xs => congrArg (Bind.bind _) (funext fun o => ?_))
    congr 1; dsimp only [pollOfList]
    by_cases ha : xs.any (fun x => x == some .aborted) = true
    · simp only [ha, ↓reduceIte, List.any_append, Bool.true_or]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.any_append, Bool.false_or]
      cases o with
      | none => by_cases hd : xs.all isDeliveredBit = true <;> simp [hd, isDeliveredBit]
      | some o =>
        cases o with
        | delivered _ =>
          by_cases hd : xs.all isDeliveredBit = true <;> simp [hd, isDeliveredBit, deliveredBit]
        | aborted => by_cases hd : xs.all isDeliveredBit = true <;> simp [hd]

private theorem isOraclePPTOn_lowerWith_rangeQuery {α : Type} {ea : α ↪ List Bool}
    {count lim : α → ℕ} {q : α → ℕ → DynSessionCall ℕ 2 (OTInput Bool)}
    (hcount : ComputableInPolyTime count ea encUnary) (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime (fun p : α × ℕ => q p.1 p.2) (encProd ea encUnary)
      bitOTDynPort.query) :
    IsOraclePPTOn (Operation := Unit) ea encPollList fun a =>
      lowerOT (lim a) (rangeQueryLoop (q a) (count a)) := by
  have hstep : IsOraclePPTOn (Operation := Unit) (encProd ea encUnary) fotBoolPartyPort.reply
      fun p : α × ℕ => lowerOT (lim p.1) (queryBitOT (q p.1 p.2)) :=
    bitOTDynPort.isOraclePPTOn_netCall hq (by realize_ppt)
  exact (IsOraclePPTOn.mapMWith (ComputableInPolyTime.range.comp hcount) hstep).of_eq fun a =>
    (lowerWith_mapM (lim a) _ _).symm

private theorem isOraclePPTOn_lowerWith_unitRange {α : Type} {ea : α ↪ List Bool}
    {count lim : α → ℕ} {q : α → ℕ → DynSessionCall ℕ 2 (OTInput Bool)}
    (hcount : ComputableInPolyTime count ea encUnary) (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime (fun p : α × ℕ => q p.1 p.2) (encProd ea encUnary)
      bitOTDynPort.query) :
    IsOraclePPTOn (Operation := Unit) ea encUnit fun a => lowerOT (lim a)
        ((fun _ => ()) <$> rangeQueryLoop (q a) (count a)) :=
  ((isOraclePPTOn_lowerWith_rangeQuery hcount hlim hq).map
    (ComputableInPolyTime.const ())).of_eq fun a => (lowerWith_map (lim a) _ _).symm

@[local fun_prop] private theorem computable_mkDynCall {α : Type} {ea : α ↪ List Bool}
    {sid : α → ℕ} {pq : α → Fin 2 × OTInput Bool} (hsid : ComputableInPolyTime sid ea encUnary)
    (hpq : ComputableInPolyTime pq ea fotBoolPartyPort.query) : ComputableInPolyTime
      (fun a => (⟨sid a, (pq a).1, (pq a).2⟩ : DynSessionCall ℕ 2 (OTInput Bool)))
      ea bitOTDynPort.query := by
  have hb := ComputableInPolyTime.unary_to_binary.comp hsid
  exact (show ComputableInPolyTime (fun a => (sid a, pq a)) ea
    (encProd encNat fotBoolPartyPort.query) by realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem computable_otInputSendBit {α : Type} {ea : α ↪ List Bool}
    {b0 b1 : α → Bool} (h0 : ComputableInPolyTime b0 ea encBool)
    (h1 : ComputableInPolyTime b1 ea encBool) :
    ComputableInPolyTime (fun a => ((0 : Fin 2), OTInput.send ⟨b0 a, b1 a⟩))
      ea fotBoolPartyPort.query :=
  (ComputableInPolyTime.of_finite (encIn := encProd encBool encBool)
    (encOut := fotBoolPartyPort.query)
    fun p => ((0 : Fin 2), OTInput.send ⟨p.1, p.2⟩)).comp (h0.prod h1)

@[local fun_prop] private theorem computable_otInputChooseBit {α : Type} {ea : α ↪ List Bool}
    {b : α → Bool} (hb : ComputableInPolyTime b ea encBool) :
    ComputableInPolyTime (fun a => ((1 : Fin 2), OTInput.choose (b a)))
      ea fotBoolPartyPort.query :=
  (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := fotBoolPartyPort.query)
    fun b => ((1 : Fin 2), OTInput.choose b)).comp hb

@[local fun_prop] private theorem computable_bitsGetD {α : Type} {ea : α ↪ List Bool}
    {xs : α → List Bool} {idx : α → ℕ} {d : Bool}
    (hxs : ComputableInPolyTime xs ea encBits) (hidx : ComputableInPolyTime idx ea encUnary) :
    ComputableInPolyTime (fun a => (xs a).getD (idx a) d) ea encBool :=
  ComputableInPolyTime.bitsGetDWithInput hxs hidx d

@[local fun_prop] private theorem computable_dynSendBit {α : Type} {ea : α ↪ List Bool}
    {sid : α → ℕ} {b0 b1 : α → Bool} (hsid : ComputableInPolyTime sid ea encUnary)
    (h0 : ComputableInPolyTime b0 ea encBool) (h1 : ComputableInPolyTime b1 ea encBool) :
    ComputableInPolyTime
      (fun a => ({ sid := sid a, party := 0, input := OTInput.send ⟨b0 a, b1 a⟩ } :
        DynSessionCall ℕ 2 (OTInput Bool))) ea bitOTDynPort.query :=
  computable_mkDynCall hsid
    ((ComputableInPolyTime.of_finite (encIn := encProd encBool encBool)
      (encOut := fotBoolPartyPort.query)
      fun p => ((0 : Fin 2), OTInput.send ⟨p.1, p.2⟩)).comp (h0.prod h1))

@[local fun_prop] private theorem computable_dynChooseBit {α : Type} {ea : α ↪ List Bool}
    {sid : α → ℕ} {b : α → Bool} (hsid : ComputableInPolyTime sid ea encUnary)
    (hb : ComputableInPolyTime b ea encBool) :
    ComputableInPolyTime
      (fun a => ({ sid := sid a, party := 1, input := OTInput.choose (b a) } :
        DynSessionCall ℕ 2 (OTInput Bool))) ea bitOTDynPort.query :=
  computable_mkDynCall hsid
    ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := fotBoolPartyPort.query)
      fun b => ((1 : Fin 2), OTInput.choose b)).comp hb)

private theorem oppt_pollList {α : Type} {ea : α ↪ List Bool} (len : ℕ → ℕ)
    (hlen : ComputableInPolyTime len encUnary encUnary)
    {p : α → PPTParam 2} (hp : ComputableInPolyTime p ea (encPPTParam 2)) :
    IsOraclePPTOn (Operation := Unit) ea encPollList fun a => lowerOT (p a).replyBound
        (rangeQueryLoop (fun i => ⟨i, 1, .query⟩) (stringOTCount len (p a).secParam)) :=
  isOraclePPTOn_lowerWith_rangeQuery (by realize_ppt) (by realize_ppt)
    (computable_mkDynCall (by realize_ppt)
      (ComputableInPolyTime.const (encOut := fotBoolPartyPort.query) ((1 : Fin 2), OTInput.query)))

/-! ### Party and network handler strict-PPT proofs -/

private abbrev PartyIn : Type := (PPTParam 2 × StringOTState) × (Fin 2 × OTInput (List Bool))
private abbrev NetIn : Type := (PPTParam 2 × StringOTState) × StringOTNetQ
private noncomputable abbrev encPartyIn : PartyIn ↪ List Bool :=
  encProd (encProd (encPPTParam 2) stringOTCodec.enc) fotFixedLenPartyPort.query
private noncomputable abbrev encNetIn : NetIn ↪ List Bool :=
  encProd (encProd (encPPTParam 2) stringOTCodec.enc) stringOTNetPort.query

private def sendBranchProg (len : ℕ → ℕ) (x : PartyIn) : ProbOracleComp BitOTDynSpec PartyOut :=
  let N := stringOTCount len x.1.1.secParam
  if decide ((0 : Fin 2) ∉ x.1.1.corrupted) && x.1.2.sender.msgs.isNone then do
    let r0 ← ProbOracleComp.sample (uniformBits N)
    let r1 ← ProbOracleComp.sample (uniformBits N)
    sendBitOTLoop r0 r1 N
    return (none,
      { sender := ⟨some (fitOTMessages (len x.1.1.secParam) (otBitsInputMsgs x.2.2)),
          some (r0, r1), x.1.2.sender.sentCipher⟩,
        receiver := ⟨x.1.2.receiver.choice, x.1.2.receiver.recvCipher, x.1.2.receiver.aborted⟩ })
  else pure (none, x.1.2)

private def chooseBranchProg (len : ℕ → ℕ) (x : PartyIn) : ProbOracleComp BitOTDynSpec PartyOut :=
  if decide ((1 : Fin 2) ∉ x.1.1.corrupted) && x.1.2.receiver.choice.isNone then do
    chooseBitOTLoop (otBitsInputChoice x.2.2) (stringOTCount len x.1.1.secParam)
    return (none,
      { sender := ⟨x.1.2.sender.msgs, x.1.2.sender.masks, x.1.2.sender.sentCipher⟩,
        receiver := ⟨some (otBitsInputChoice x.2.2), x.1.2.receiver.recvCipher,
          x.1.2.receiver.aborted⟩ })
  else pure (none, x.1.2)

private def queryPost (len : ℕ → ℕ) (x : PartyIn) (outs : List (Option (OTOutput Bool))) :
    PartyOut :=
  if outs.any (fun o => o == some .aborted) then (some .aborted, x.1.2)
  else if outs.all isDeliveredBit && x.1.2.receiver.choice.isSome &&
      x.1.2.receiver.recvCipher.isSome then
    let b := x.1.2.receiver.choice.getD false
    let c := x.1.2.receiver.recvCipher.getD ⟨[], [], [], []⟩
    (some (.delivered (maskMsg b (len x.1.1.secParam) (stringOTHashInput len x.1.1.secParam)
      (c.ct b) (c.seed b) (outs.map deliveredBit))), x.1.2)
  else (none, x.1.2)

private def queryBranchProg (len : ℕ → ℕ) (x : PartyIn) : ProbOracleComp BitOTDynSpec PartyOut :=
  if decide ((1 : Fin 2) ∉ x.1.1.corrupted) then
    if x.1.2.receiver.aborted then pure (some .aborted, x.1.2)
    else do
      let outs ← rangeQueryLoop (fun i => ⟨i, 1, .query⟩) (stringOTCount len x.1.1.secParam)
      return queryPost len x outs
  else pure (none, x.1.2)

private theorem oppt_sendBranch (len : ℕ → ℕ) (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) encPartyIn encPartyOut
      fun x => lowerOT x.1.1.replyBound (sendBranchProg len x) := by
  have _ := otBitsInputMsgs
  refine bitOTDynIface.isOraclePPTOn_lowerWith_cond
    (by realize_ppt [encPartyIn, fotFixedLenPartyPort, WordPort.party]) ?_
    (bitOTDynIface.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  refine bitOTDynIface.isOraclePPTOn_lowerWith_sampleBind
    (ComputableInPolyTime.uniformBits (by realize_ppt)) ?_
  refine bitOTDynIface.isOraclePPTOn_lowerWith_sampleBind
    (ComputableInPolyTime.uniformBits (by realize_ppt)) ?_
  have hloop : IsOraclePPTOn (Operation := Unit) (encProd (encProd encPartyIn encBits) encBits)
      encUnit fun z => lowerOT z.1.1.1.1.replyBound
        (sendBitOTLoop z.1.2 z.2 (stringOTCount len z.1.1.1.1.secParam)) := by
    simp only [sendBitOTLoop_eq]
    exact isOraclePPTOn_lowerWith_unitRange (by realize_ppt) (by realize_ppt)
      (by realize_ppt [encPartyIn, fotFixedLenPartyPort, WordPort.party])
  exact bitOTDynIface.isOraclePPTOn_lowerWith_bind hloop
    (bitOTDynIface.isOraclePPTOn_lowerWith_pure
      (by realize_ppt [encPartyIn, fotFixedLenPartyPort, WordPort.party]))

private theorem oppt_chooseBranch (len : ℕ → ℕ)
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) encPartyIn encPartyOut fun x =>
      lowerOT x.1.1.replyBound (chooseBranchProg len x) := by
  refine bitOTDynIface.isOraclePPTOn_lowerWith_cond
    (by realize_ppt [encPartyIn, fotFixedLenPartyPort, WordPort.party]) ?_
    (bitOTDynIface.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  have hloop : IsOraclePPTOn (Operation := Unit) encPartyIn encUnit fun x =>
      lowerOT x.1.1.replyBound
        (chooseBitOTLoop (otBitsInputChoice x.2.2) (stringOTCount len x.1.1.secParam)) := by
    simp only [chooseBitOTLoop_eq]
    exact isOraclePPTOn_lowerWith_unitRange (by realize_ppt) (by realize_ppt)
      (by realize_ppt [encPartyIn, fotFixedLenPartyPort, WordPort.party])
  exact bitOTDynIface.isOraclePPTOn_lowerWith_bind hloop
    (bitOTDynIface.isOraclePPTOn_lowerWith_pure
      (by realize_ppt [encPartyIn, fotFixedLenPartyPort, WordPort.party]))

private theorem oppt_queryBranch (len : ℕ → ℕ) (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) encPartyIn encPartyOut fun x =>
      lowerOT x.1.1.replyBound (queryBranchProg len x) := by
  have _ := finite_otOutputBool
  have hany := computable_anyAborted (ea := encPartyIn)
  have hall := computable_allDelivered (ea := encPartyIn)
  have hmap := ComputableInPolyTime.mapToBitsWithInput (f := fun _ o => deliveredBit o)
    (ComputableInPolyTime.snd encPartyIn encPollList)
    ((ComputableInPolyTime.of_finite (encIn := fotBoolPartyPort.reply) (encOut := encBool)
      deliveredBit).comp (.snd _ _))
  refine bitOTDynIface.isOraclePPTOn_lowerWith_cond
    (by realize_ppt [encPartyIn, fotFixedLenPartyPort, WordPort.party]) ?_
    (bitOTDynIface.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  refine bitOTDynIface.isOraclePPTOn_lowerWith_cond (by realize_ppt)
    (bitOTDynIface.isOraclePPTOn_lowerWith_pure (by realize_ppt)) ?_
  exact bitOTDynIface.isOraclePPTOn_lowerWith_bind
    (oppt_pollList len hlen (p := fun x : PartyIn => x.1.1) (by realize_ppt))
    (bitOTDynIface.isOraclePPTOn_lowerWith_pure (by realize_ppt [queryPost]))

private def partyTag (x : PartyIn) : Fin 4 :=
  if x.2.1 == 0 then if otBitsInputTag x.2.2 == 0 then 0 else 3
  else if otBitsInputTag x.2.2 == 1 then 1
  else if otBitsInputTag x.2.2 == 2 then 2
  else 3

private theorem oppt_stringOT_party (len : ℕ → ℕ)
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) encPartyIn encPartyOut fun x => lowerOT x.1.1.replyBound
        (((stringOTHybrid len x.1.1.secParam x.1.1.corrupted).handle (.inl x.2)).run x.1.2) := by
  let branch : Fin 4 → PartyIn → FunctionOracleComp Unit PartyOut
    | 0 => fun x => lowerOT x.1.1.replyBound (sendBranchProg len x)
    | 1 => fun x => lowerOT x.1.1.replyBound (chooseBranchProg len x)
    | 2 => fun x => lowerOT x.1.1.replyBound (queryBranchProg len x)
    | 3 => fun x => lowerOT x.1.1.replyBound (pure (none, x.1.2))
  refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinEnum (Fin 4))
    (tag := partyTag) (branch := branch)
    (by realize_ppt [partyTag, encPartyIn, fotFixedLenPartyPort, WordPort.party])
    fun t => by fin_cases t; exacts [oppt_sendBranch len hlen, oppt_chooseBranch len hlen,
      oppt_queryBranch len hlen,
      bitOTDynIface.isOraclePPTOn_lowerWith_pure (by realize_ppt)]).of_eq
    fun ⟨⟨p, s⟩, ⟨i, inp⟩⟩ => ?_
  rcases s with ⟨⟨ms, mk, sc⟩, ⟨ch, rc, ab⟩⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rcases inp with msgs | b | _
  · rw [show partyTag ((p, _), 0, .send msgs) = 0 by simp [partyTag, otBitsInputTag, otInputEquiv]]
    dsimp only [branch, sendBranchProg, stringOTHybrid, StateT.run, otBitsInputMsgs, otInputEquiv,
      Equiv.coe_fn_mk, Sum.elim_inl]
    by_cases h0 : (0 : Fin 2) ∈ p.corrupted <;> cases ms <;> simp [h0] <;> rfl
  · simp [branch, partyTag, otBitsInputTag, otInputEquiv, stringOTHybrid, StateT.run]; rfl
  · simp [branch, partyTag, otBitsInputTag, otInputEquiv, stringOTHybrid, StateT.run]; rfl
  · simp [branch, partyTag, otBitsInputTag, otInputEquiv, stringOTHybrid, StateT.run]; rfl
  · rw [show partyTag ((p, _), 1, .choose b) = 1 by simp [partyTag, otBitsInputTag, otInputEquiv]]
    dsimp only [branch, chooseBranchProg, stringOTHybrid, StateT.run, otBitsInputChoice,
      otInputEquiv, Equiv.coe_fn_mk, Sum.elim_inr]
    by_cases h1 : (1 : Fin 2) ∈ p.corrupted <;> cases ch <;> simp [h1] <;> rfl
  · rw [show partyTag ((p, _), 1, .query) = 2 by simp [partyTag, otBitsInputTag, otInputEquiv]]
    dsimp only [branch, queryBranchProg, stringOTHybrid, StateT.run]
    by_cases h1 : (1 : Fin 2) ∈ p.corrupted
    · simp [h1]; rfl
    · cases ab
      · simp only [one_ne_zero, h1, Bool.false_eq_true, ↓reduceIte]
        rw [pollBitOTLoop_eq, bind_map_left]
        refine congrArg (lowerOT p.replyBound) (congrArg (Bind.bind _) (funext fun outs => ?_))
        dsimp only [queryPost, pollOfList]
        by_cases ha : outs.any (fun o => o == some .aborted) = true <;>
          by_cases hd : outs.all isDeliveredBit = true <;>
          simp only [ha, hd, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rcases ch with _ | b <;> rcases rc with _ | c <;> simp
      · simp [h1]; rfl

private def corruptCipherStep (x : NetIn) : NetOut :=
  (.ack, if decide ((0 : Fin 2) ∈ x.1.1.corrupted) && decide ((1 : Fin 2) ∉ x.1.1.corrupted) &&
      !x.1.2.receiver.aborted && x.1.2.receiver.recvCipher.isNone then
    { sender := ⟨x.1.2.sender.msgs, x.1.2.sender.masks, x.1.2.sender.sentCipher⟩
      receiver := ⟨x.1.2.receiver.choice, some (stringOTNetQCipher x.2),
        x.1.2.receiver.aborted⟩ }
  else x.1.2)

private def deliverCipherStep (x : NetIn) : NetOut :=
  (.ack, if decide ((0 : Fin 2) ∉ x.1.1.corrupted) && decide ((1 : Fin 2) ∉ x.1.1.corrupted) &&
      !x.1.2.receiver.aborted && x.1.2.receiver.recvCipher.isNone &&
      x.1.2.sender.sentCipher.isSome then
    { sender := ⟨x.1.2.sender.msgs, x.1.2.sender.masks, x.1.2.sender.sentCipher⟩
      receiver := ⟨x.1.2.receiver.choice, x.1.2.sender.sentCipher, x.1.2.receiver.aborted⟩ }
  else x.1.2)

private def mkReadCipher (len : ℕ → ℕ) (x : NetIn) (s0 s1 : List Bool) : StringOTCipher :=
  let l := len x.1.1.secParam; let M := stringOTHashInput len x.1.1.secParam
  let msgs := x.1.2.sender.msgs.getD ⟨[], []⟩; let ms := x.1.2.sender.masks.getD ([], [])
  { seed0 := s0, seed1 := s1, ct0 := maskMsg false l M msgs.m₀ s0 ms.1,
    ct1 := maskMsg true l M msgs.m₁ s1 ms.2 }

private def readCipherProg (len : ℕ → ℕ) (x : NetIn) : ProbOracleComp BitOTDynSpec NetOut :=
  if decide ((0 : Fin 2) ∉ x.1.1.corrupted) && x.1.2.sender.sentCipher.isNone &&
      x.1.2.sender.msgs.isSome && x.1.2.sender.masks.isSome then do
    let w := len x.1.1.secParam * stringOTHashInput len x.1.1.secParam
    let s0 ← ProbOracleComp.sample (uniformBits w)
    let s1 ← ProbOracleComp.sample (uniformBits w)
    let c := mkReadCipher len x s0 s1
    return (.cipher (some c),
      { sender := ⟨x.1.2.sender.msgs, x.1.2.sender.masks, some c⟩
        receiver := ⟨x.1.2.receiver.choice, x.1.2.receiver.recvCipher,
          x.1.2.receiver.aborted⟩ })
  else pure (.cipher none, x.1.2)

private def abortPost (x : NetIn) (outs : List (Option (OTOutput Bool))) : NetOut :=
  if !(outs.any (fun o => o == some .aborted)) && outs.all isDeliveredBit then (.ack, x.1.2)
  else (.ack, { sender := ⟨x.1.2.sender.msgs, x.1.2.sender.masks, x.1.2.sender.sentCipher⟩,
                receiver := ⟨x.1.2.receiver.choice, x.1.2.receiver.recvCipher, true⟩ })

private def abortBranchProg (len : ℕ → ℕ) (x : NetIn) : ProbOracleComp BitOTDynSpec NetOut :=
  if decide ((1 : Fin 2) ∈ x.1.1.corrupted) || x.1.2.receiver.aborted then pure (.ack, x.1.2)
  else if x.1.2.receiver.choice.isSome && x.1.2.receiver.recvCipher.isSome then do
    let outs ← rangeQueryLoop (fun i => ⟨i, 1, .query⟩) (stringOTCount len x.1.1.secParam)
    return abortPost x outs
  else pure (.ack, { sender := ⟨x.1.2.sender.msgs, x.1.2.sender.masks, x.1.2.sender.sentCipher⟩,
                     receiver := ⟨x.1.2.receiver.choice, x.1.2.receiver.recvCipher, true⟩ })

private theorem oppt_readCipher (len : ℕ → ℕ) (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) encNetIn encNetOut
      fun x => lowerOT x.1.1.replyBound (readCipherProg len x) := by
  refine bitOTDynIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_
    (bitOTDynIface.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  refine bitOTDynIface.isOraclePPTOn_lowerWith_sampleBind
    (ComputableInPolyTime.uniformBits (by realize_ppt)) ?_
  refine bitOTDynIface.isOraclePPTOn_lowerWith_sampleBind
    (ComputableInPolyTime.uniformBits (by realize_ppt))
    (bitOTDynIface.isOraclePPTOn_lowerWith_pure (by realize_ppt [mkReadCipher]))

private theorem oppt_abortBranch (len : ℕ → ℕ) (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) encNetIn encNetOut
      fun x => lowerOT x.1.1.replyBound (abortBranchProg len x) := by
  have _ := finite_otOutputBool
  have hany := computable_anyAborted (ea := encNetIn)
  have hall := computable_allDelivered (ea := encNetIn)
  refine bitOTDynIface.isOraclePPTOn_lowerWith_cond (by realize_ppt)
    (bitOTDynIface.isOraclePPTOn_lowerWith_pure (by realize_ppt)) ?_
  refine bitOTDynIface.isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_
    (bitOTDynIface.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  exact bitOTDynIface.isOraclePPTOn_lowerWith_bind
    (oppt_pollList len hlen (p := fun x : NetIn => x.1.1) (by realize_ppt))
    (bitOTDynIface.isOraclePPTOn_lowerWith_pure (by realize_ppt [abortPost]))

private theorem oppt_stringOT_net (len : ℕ → ℕ)
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) encNetIn encNetOut fun x => lowerOT x.1.1.replyBound
        (((stringOTHybrid len x.1.1.secParam x.1.1.corrupted).handle (.inr x.2)).run x.1.2) := by
  let branch : Fin 4 → NetIn → FunctionOracleComp Unit NetOut
    | 0 => fun x => lowerOT x.1.1.replyBound (pure (corruptCipherStep x))
    | 1 => fun x => lowerOT x.1.1.replyBound (readCipherProg len x)
    | 2 => fun x => lowerOT x.1.1.replyBound (pure (deliverCipherStep x))
    | 3 => fun x => lowerOT x.1.1.replyBound (abortBranchProg len x)
  refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinEnum (Fin 4))
    (tag := fun x : NetIn => stringOTNetQTag x.2) (branch := branch) (by realize_ppt) fun t => by
      fin_cases t
      exacts [bitOTDynIface.isOraclePPTOn_lowerWith_pure (by realize_ppt [corruptCipherStep]),
        oppt_readCipher len hlen,
        bitOTDynIface.isOraclePPTOn_lowerWith_pure (by realize_ppt [deliverCipherStep]),
        oppt_abortBranch len hlen]).of_eq fun ⟨⟨p, s⟩, q⟩ => ?_
  cases q with
  | corruptCipher _ =>
    dsimp only [branch, corruptCipherStep, stringOTHybrid, StateT.run, stringOTNetQTag,
      stringOTNetQCipher, stringOTNetQEquiv, Equiv.coe_fn_mk, Sum.elim_inl]
    split_ifs <;> rfl
  | readCipher =>
    dsimp only [branch, readCipherProg, mkReadCipher, stringOTHybrid, StateT.run, stringOTNetQTag,
      stringOTNetQEquiv, Equiv.coe_fn_mk, Sum.elim_inr]
    congr 1
    by_cases h0 : (0 : Fin 2) ∈ p.corrupted <;> cases s.sender.sentCipher <;>
      cases s.sender.msgs <;> cases s.sender.masks <;> simp [h0]
  | deliverCipher =>
    dsimp only [branch, deliverCipherStep, stringOTHybrid, StateT.run, stringOTNetQTag,
      stringOTNetQEquiv, Equiv.coe_fn_mk, Sum.elim_inr]
    congr 1
    rcases s with ⟨⟨ms, mk, sc⟩, ⟨ch, rc, ab⟩⟩
    by_cases h0 : (0 : Fin 2) ∈ p.corrupted <;> by_cases h1 : (1 : Fin 2) ∈ p.corrupted <;>
      cases ab <;> cases rc <;> cases sc <;> simp [h0, h1]
  | abort =>
    dsimp only [branch, abortBranchProg, stringOTHybrid, StateT.run, stringOTNetQTag,
      stringOTNetQEquiv, Equiv.coe_fn_mk, Sum.elim_inr]
    congr 1
    by_cases h1 : (1 : Fin 2) ∈ p.corrupted <;> cases s.receiver.aborted
    · simp [h1]
    · simp [h1]
    · simp only [h1, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · rw [pollBitOTLoop_eq, bind_map_left]
        refine congrArg (Bind.bind _) (funext fun outs => ?_)
        dsimp only [abortPost, pollOfList]
        by_cases ha : outs.any (fun o => o == some .aborted) = true <;>
          by_cases hd : outs.all isDeliveredBit = true <;>
          simp only [ha, hd, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
      · rfl
    · simp [h1]

/-! ### Certificate assembly -/

private theorem oppt_stringOT_branch {Q R ch : Type} [Finite ch] (port : WordPort Q R)
    {f : (PPTParam 2 × StringOTState) × Q → FunctionOracleComp Unit (R × StringOTState)}
    (hf : IsOraclePPTOn (encProd (encProd (encPPTParam 2) stringOTCodec.enc) port.query)
      (encProd port.reply stringOTCodec.enc) f) :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite ch) encBits)
      (encProd encBits encBits) fun x =>
        (fun r => (port.reply r.1, stringOTCodec.enc r.2)) <$>
          f ((x.1, stringOTCodec.decode x.2.2), port.queryDecoder.decode x.2.1.2) := by
  have hsd : ComputableInPolyTime stringOTCodec.decode encBits stringOTCodec.enc :=
    (computable_encodeStringOT_of_raw.comp stringOTRawDecoder.computableInPolyTime).of_enc_eq
      fun _ => rfl
  have _ := port.queryDecoder.computableInPolyTime
  exact (hf.preprocess (by unfold encHandlerCall; realize_ppt)).map
    (ComputableInPolyTime.of_eq fun _ => rfl)

private abbrev netGrowth (len : ℕ → ℕ) (p : PPTParam 2) (w : List Bool) : ℕ :=
  8 * (len p.secParam * stringOTHashInput len p.secParam) + 6 * len p.secParam +
    6 * stringOTCount len p.secParam +
    2 * (stringOTNetPort.query (stringOTNetPort.queryDecoder.decode w)).length + 8

private theorem stringOTHybridCert_preserve (len : ℕ → ℕ) (p : PPTParam 2)
    (req : (WordInterface.protocol fotFixedLenPartyPort stringOTNetPort).Channel × List Bool)
    (s : StringOTState) {res : List Bool × List Bool}
    (hres : res ∈ OracleComp.support (wordHandle (stringOTHybrid len) bitOTDynIface
      (WordInterface.protocol fotFixedLenPartyPort stringOTNetPort) (fun _ _ => stringOTCodec)
      p req (stringOTCodec.enc s))) :
    res.2.length ≤ (stringOTCodec.enc s).length + netGrowth len p req.2 := by
  dsimp only [wordHandle] at hres
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  have hdec := stringOTCodec.decode_enc s
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩ <;>
    (change y ∈ OracleComp.support (lowerOT p.replyBound (((stringOTHybrid len p.secParam
      p.corrupted).handle _).run (stringOTCodec.decode (stringOTCodec.enc s)))) at hy;
     rw [hdec] at hy)
  · exact (step_bound_party len p _ s hy).2.trans (by dsimp only [netGrowth]; omega)
  · exact (step_bound_net len p _ s hy).2.trans
      (by dsimp only [netGrowth, WordInterface.net]; omega)

private theorem stringOTHybridCert_growth_poly {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    PolyBounded (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      fun pair => netGrowth len pair.1 pair.2 := by
  have hlenP : PolyBounded (fun pair : PPTParam 2 × List Bool =>
      (encProd (encPPTParam 2) encBits pair).length) (fun pair => len pair.1.secParam) := by
    have hl : ComputableInPolyTime (fun pair : PPTParam 2 × List Bool => len pair.1.secParam)
        (encProd (encPPTParam 2) encBits) encUnary := by realize_ppt
    have hu : ∀ n : ℕ, (encUnary n).length = n := fun _ => List.length_replicate
    simpa only [hu] using hl.polyBounded_length
  have hsec := polyBounded_secParam_of
    (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
  have hw := stringOTNetPort.queryDecoder.computableInPolyTime.polyBounded_length.comp
    (g := Prod.snd) (ComputableInPolyTime.snd (encPPTParam 2) encBits).polyBounded_length
  dsimp only [netGrowth, stringOTCount, stringOTHashInput]; growth_poly

private noncomputable def stringOTHybridCert {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    PPTCertificate (stringOTHybrid len)
      (WordInterface.net (WordPort.dynParty Decoder.nat fotBoolPartyPort))
      (WordInterface.protocol fotFixedLenPartyPort stringOTNetPort) where
  codec _ _ := stringOTCodec
  init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
    (stringOTCodec.enc {})).isPPTOn.congr fun _ => by simp only [stringOTHybrid, map_pure]; rfl
  normalize := (computable_encodeStringOT_of_raw.comp
    stringOTRawDecoder.computableInPolyTime).encoding_comp.comp (.snd _ _)
  handle := by
    let iE := WordInterface.protocol fotFixedLenPartyPort stringOTNetPort
    refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
      (tag := fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool => x.2.1.1)
      (branch := fun c x => wordHandle (stringOTHybrid len) bitOTDynIface iE
        (fun _ _ => stringOTCodec) x.1 (c, x.2.1.2) x.2.2)
      (by unfold encHandlerCall; realize_ppt) ?_
    rintro (⟨⟩ | ⟨⟩)
    · exact (oppt_stringOT_branch fotFixedLenPartyPort (oppt_stringOT_party len hlen)).congr
        fun _ _ _ _ => rfl
    · exact (oppt_stringOT_branch stringOTNetPort (oppt_stringOT_net len hlen)).congr
        fun _ _ _ _ => rfl
  growth := netGrowth len
  growth_poly := stringOTHybridCert_growth_poly hlen
  preserve p req s _ hres := stringOTHybridCert_preserve len p req s hres

/-- In the word-port UC model over `(fotFixedLenPartyPort, stringOTNetPort)` and dynamic-SID
`fotBoolPartyPort`, `stringOTHybrid len` is uniform strict PPT whenever `len` is computable in
polynomial time from unary `κ` to unary `len κ`. -/
theorem stringOTHybrid_isPPT {len : ℕ → ℕ} (hlen : ComputableInPolyTime len encUnary encUnary) :
    DynHybridProtocol.IsPPT Decoder.nat (stringOTHybrid len)
      fotFixedLenPartyPort stringOTNetPort fotBoolPartyPort := ⟨stringOTHybridCert hlen⟩

/-! ### Checked shared-ciphertext codec witnesses -/

private example :
    let c : StringOTCipher := ⟨[true], [false], [true, true], []⟩
    let sEq : StringOTState :=
      { sender := { sentCipher := some c }, receiver := { recvCipher := some c } }
    let sNe : StringOTState :=
      { sender := { sentCipher := some c }, receiver := { recvCipher := some ⟨[], [], [], []⟩ } }
    stringOTCodec.decode (stringOTCodec.enc sEq) = sEq ∧
      stringOTCodec.decode (stringOTCodec.enc sNe) = sNe ∧
      encodeRecvMode (some c) (some c) = some none :=
  ⟨stringOTCodec.decode_enc _, stringOTCodec.decode_enc _, rfl⟩

end Cslib.Crypto.Protocols.UC

end
