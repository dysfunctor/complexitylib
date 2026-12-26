/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT.WordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Tactic.EncLen

/-!
# Per-Step State-Growth, Reply-Length, and Request-Cost Bounds for `stringOTSimWord`

Proves three uniform per-activation bounds for `stringOTSimWord len` (`SimWord.Core`) over
`fotFixedLenIdealNetPort` and `stringOTRoutedNetPort` from arbitrary decoded states
`s : StringOTSimWordState` (including off-trace states, and independent of `PPTParam.replyBound`):

1. **Global reply-length bound:** every supported reply has encoded length at most
   `simReplyBound len κ := 4 * (len κ * stringOTHashInput len κ) + 3 * len κ + 16`.
2. **Additive encoded-state growth bound:** every supported successor state grows
   `(encStringOTSimWordState s).length` by at most
   `simStepGrowth len κ (stringOTRoutedNetPort.query q).length`, which is linear in `|q|` and
   polynomial in `(κ, len κ)` with zero dependence on `PPTParam.replyBound`.
3. **Ideal request-cost bound:** every activation spends at most `3 * len κ + 32` units of
   `(WordInterface.net fotFixedLenIdealNetPort).requestCost`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal.simReplyBound`,
  `Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal.simStepGrowth`: explicit per-activation
  reply-length and additive state-growth bounds.

## Main results

* `Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal.bounds_simHandleWord`: joint reply-length
  and additive encoded-state growth bound on every activation of `simHandleWord`.
* `Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal.isCostBounded_simHandleWord`: uniform
  `3 * len κ + 32` ideal `requestCost` bound on every activation of `simHandleWord`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal

open Turing.MultiTapeTM Cslib.Probability Cslib.BitString
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.StringOT

/-! ### Explicit reply and additive state-growth bounds -/

/-- Encoded bit length of a simulator word state. -/
abbrev simStateLen (s : StringOTSimWordState) : ℕ :=
  (encStringOTSimWordState s).length

/-- Global per-activation reply-length bound for `stringOTSimWord len` at security parameter `κ`. -/
abbrev simReplyBound (len : ℕ → ℕ) (κ : ℕ) : ℕ :=
  4 * (len κ * stringOTHashInput len κ) + 3 * len κ + 16

/-- Additive encoded-state growth bound for `stringOTSimWord len` at security parameter `κ` and
encoded query length `qLen`. -/
abbrev simStepGrowth (len : ℕ → ℕ) (κ qLen : ℕ) : ℕ :=
  8 * (len κ * stringOTHashInput len κ) + 6 * len κ + stringOTCount len κ + 16 * qLen + 128

private abbrev SimOut : Type :=
  RoutedNetR (OTOutput (List Bool)) StringOTCompNetR × StringOTSimWordState

private abbrev SimStepOK (len : ℕ → ℕ) (κ qLen : ℕ) (s : StringOTSimWordState) (y : SimOut) :
    Prop :=
  (stringOTRoutedNetPort.reply y.1).length ≤ simReplyBound len κ ∧
    simStateLen y.2 ≤ simStateLen s + simStepGrowth len κ qLen

private abbrev AllSupp {α : Type} (P : α → Prop) (m : ProbOracleComp IdealNetSpec α) : Prop :=
  ∀ y ∈ OracleComp.support m, P y

private theorem allSupp_pure {α : Type} {P : α → Prop} {a : α} (h : P a) :
    AllSupp P (pure a) := fun _ hy => (OracleComp.eq_of_mem_supportWith_pure hy) ▸ h

private theorem allSupp_bind {α β : Type} {P : β → Prop} {m : ProbOracleComp IdealNetSpec α}
    {k : α → ProbOracleComp IdealNetSpec β} (hk : ∀ a, AllSupp P (k a)) :
    AllSupp P (m >>= k) := fun _ hy => by
  obtain ⟨a, -, hka⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  exact hk a _ hka

private theorem allSupp_sample_bind {α β : Type} {P : β → Prop} {p : ProbComp α}
    {k : α → ProbOracleComp IdealNetSpec β}
    (hk : ∀ a ∈ p.eval.support, AllSupp P (k a)) :
    AllSupp P (ProbOracleComp.sample p >>= k) := fun _ hy => by
  obtain ⟨a, ha, hka⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  change a ∈ OracleComp.support (ProbOracleComp.sample p) at ha
  rw [ProbOracleComp.support_sample] at ha
  exact hk a ha _ hka

private theorem allSupp_ite {α : Type} {P : α → Prop} {c : Prop} [Decidable c]
    {t e : ProbOracleComp IdealNetSpec α} (ht : AllSupp P t) (he : AllSupp P e) :
    AllSupp P (if c then t else e) := by
  split_ifs
  · exact ht
  · exact he

/-! ### Exact encoding lengths for simulator state and wire ports -/

private theorem length_encStringOTSimWordState (s : StringOTSimWordState) :
    simStateLen s =
      2 * (encList (encProd encNat encOTBoolState) s.sub).length +
      2 * (encSilentOption encStringOTCipher s.sentCipher).length +
      2 * (encSilentOption encStringOTCipher s.recvCipher).length +
      2 * (encList (encProd encNat encBool) s.rev0).length +
      2 * (encList (encProd encNat encBool) s.rev1).length +
      (encSilentOption (encProd encBool encBits) s.extracted).length + 17 := by
  enc_len [simStateLen, encStringOTSimWordState_apply]

private theorem simStateLen_cons_sub_flags_le (s : StringOTSimWordState) (sid : ℕ)
    (st : OTState Bool) (idFlag iaFlag : Bool) :
    simStateLen ({ s with
        sub := (sid, st) :: s.sub
        idealDelivered := idFlag
        idealAborted := iaFlag } : StringOTSimWordState) ≤
      simStateLen s + 8 * (encNat sid).length + 86 := by
  have hst := length_encOTBoolState_le st
  rw [length_encStringOTSimWordState, length_encStringOTSimWordState]
  dsimp only
  enc_len [encList_cons, hst]

private theorem simStateLen_cons_sub_le (s : StringOTSimWordState) (sid : ℕ) (st : OTState Bool) :
    simStateLen { s with sub := (sid, st) :: s.sub } ≤
      simStateLen s + 8 * (encNat sid).length + 86 :=
  simStateLen_cons_sub_flags_le s sid st s.idealDelivered s.idealAborted

private theorem simStateLen_recordRev_le (s : StringOTSimWordState) (b : Bool) (sid : ℕ)
    (bit : Bool) :
    simStateLen (s.recordRev b sid bit) = simStateLen s + 8 * (encNat sid).length + 10 := by
  cases b <;> rw [StringOTSimWordState.recordRev] <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    rw [length_encStringOTSimWordState, length_encStringOTSimWordState] <;>
    enc_len [encList_cons]

private theorem simStateLen_setSentCipher_le (s : StringOTSimWordState) (c : StringOTCipher) :
    simStateLen (s.setSentCipher c) ≤ simStateLen s + 2 * (encStringOTCipher c).length + 2 := by
  dsimp only [StringOTSimWordState.setSentCipher]
  rw [length_encStringOTSimWordState, length_encStringOTSimWordState]
  dsimp only
  cases s.recvFromSent <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> enc_len

private theorem simStateLen_setExtracted_some_le (s : StringOTSimWordState) (b : Bool)
    (r : List Bool) :
    simStateLen { s with extracted := some (b, r) } ≤ simStateLen s + r.length + 4 := by
  rw [length_encStringOTSimWordState, length_encStringOTSimWordState]
  dsimp only
  enc_len

private theorem simStateLen_setExtracted_none_le (s : StringOTSimWordState) :
    simStateLen { s with extracted := none } ≤ simStateLen s := by
  rw [length_encStringOTSimWordState, length_encStringOTSimWordState]
  simp only [encSilentOption_none, List.length_nil]
  omega

private theorem simStateLen_setRecvCipher_le (s : StringOTSimWordState) (c : StringOTCipher) :
    simStateLen { s with recvCipher := some c, recvFromSent := false } ≤
      simStateLen s + 2 * (encStringOTCipher c).length + 2 := by
  rw [length_encStringOTSimWordState, length_encStringOTSimWordState]
  dsimp only
  enc_len

private theorem length_routedReply_cipher_some (c : StringOTCipher) :
    (stringOTRoutedNetPort.reply (.inr (.inl (.cipher (some c))))).length ≤
      (encStringOTCipher c).length + 4 := by
  change (encSum fotFixedLenPartyPort.reply (encSum stringOTNetPort.reply
    (encSum fotBoolPartyPort.reply fotBoolBackPort.reply))
    (.inr (.inl (.cipher (some c))))).length ≤ _
  have hnet := length_stringOTNetPort_reply (.cipher (some c))
  dsimp only at hnet
  enc_len [hnet]

private theorem length_routedReply_le_16
    (r : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
    (h : match r with
      | .inl none => True
      | .inl (some _) => False
      | .inr (.inl (.cipher (some _))) => False
      | .inr (.inl (.cipher none)) => True
      | .inr (.inl .ack) => True
      | .inr (.inr (.inl _)) => True
      | .inr (.inr (.inr _)) => True) :
    (stringOTRoutedNetPort.reply r).length ≤ 16 := by
  rcases r with (_ | _) | (((_ | _) | _) | (o | br))
  · decide
  · exact False.elim h
  · decide
  · exact False.elim h
  · decide
  · have ho := length_fotBoolPartyPort_reply_le o
    change (encSum fotFixedLenPartyPort.reply (encSum stringOTNetPort.reply
      (encSum fotBoolPartyPort.reply fotBoolBackPort.reply)) (.inr (.inr (.inl o)))).length ≤ _
    enc_len [ho]
  · have hbr := length_fotBoolBackPort_reply_le br
    change (encSum fotFixedLenPartyPort.reply (encSum stringOTNetPort.reply
      (encSum fotBoolPartyPort.reply fotBoolBackPort.reply)) (.inr (.inr (.inr br)))).length ≤ _
    enc_len [hbr]

private theorem length_cipher_le_routedQuery_corruptCipher (c : StringOTCipher) :
    (encStringOTCipher c).length ≤
      (stringOTRoutedNetPort.query (.inr (.outer (.corruptCipher c)))).length := by
  have h1 := length_encStringOTCipher_le_corruptCipher c
  change (encStringOTCipher c).length ≤ (encSum fotFixedLenPartyPort.query
    (encSum stringOTNetPort.query (encProd encNat fotBoolIdealNetPort.query))
    (.inr (.inl (.corruptCipher c)))).length
  enc_len [h1]

private theorem length_sid_le_routedQuery_sub (sid : ℕ)
    (sq : RoutedNetQ 2 (OTInput Bool) OTBackdoor) :
    (encNat sid).length ≤ (stringOTRoutedNetPort.query (.inr (.sub sid sq))).length := by
  change (encNat sid).length ≤ (encSum fotFixedLenPartyPort.query
    (encSum stringOTNetPort.query (encProd encNat fotBoolIdealNetPort.query))
    (.inr (.inr (sid, sq)))).length
  enc_len

private theorem le_simReplyBound {len : ℕ → ℕ} {κ n : ℕ} (h : n ≤ 16) :
    n ≤ simReplyBound len κ := by
  dsimp only [simReplyBound]
  omega

private theorem simStepOK_const {len : ℕ → ℕ} {κ qLen : ℕ} {s : StringOTSimWordState}
    {r : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR}
    (hr : (stringOTRoutedNetPort.reply r).length ≤ 16) :
    SimStepOK len κ qLen s (r, s) :=
  ⟨le_simReplyBound hr, Nat.le_add_right _ _⟩

private theorem simStepOK_cons_sub {len : ℕ → ℕ} {κ qLen sid : ℕ}
    (hsid : (encNat sid).length ≤ qLen) (s : StringOTSimWordState)
    {r : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR}
    (hr : (stringOTRoutedNetPort.reply r).length ≤ 16)
    (st : OTState Bool) (idFlag iaFlag : Bool) :
    SimStepOK len κ qLen s (r, ({ s with
      sub := (sid, st) :: s.sub
      idealDelivered := idFlag
      idealAborted := iaFlag } : StringOTSimWordState)) := by
  have h1 := simStateLen_cons_sub_flags_le s sid st idFlag iaFlag
  dsimp only [SimStepOK, simReplyBound, simStepGrowth]
  omega

private theorem simStepOK_freshCipher {len : ℕ → ℕ} {κ qLen : ℕ} {s s' : StringOTSimWordState}
    {c : StringOTCipher}
    (hs0 : c.seed0.length = len κ * stringOTHashInput len κ)
    (hs1 : c.seed1.length = len κ * stringOTHashInput len κ)
    (hc0 : c.ct0.length = len κ) (hc1 : c.ct1.length = len κ)
    (hs' : simStateLen s' ≤ simStateLen s + 2 * (encStringOTCipher c).length +
      stringOTCount len κ + 6) :
    SimStepOK len κ qLen s (.inr (.inl (.cipher (some c))), s') := by
  have hc : (encStringOTCipher c).length =
      4 * (len κ * stringOTHashInput len κ) + 3 * len κ + 3 := by
    rw [length_encStringOTCipher, hs0, hs1, hc0, hc1]
    omega
  have hr := length_routedReply_cipher_some c
  dsimp only [SimStepOK, simReplyBound, simStepGrowth]
  omega

/-! ### Per-handler reply and state-growth bounds -/

private theorem bounds_simReadCipherCorruptRecvWord (len : ℕ → ℕ) (κ qLen : ℕ)
    {seed0 seed1 : List Bool}
    (hs0 : seed0.length = len κ * stringOTHashInput len κ)
    (hs1 : seed1.length = len κ * stringOTHashInput len κ)
    (s : StringOTSimWordState) :
    AllSupp (SimStepOK len κ qLen s) (simReadCipherCorruptRecvWord len κ seed0 seed1 s) := by
  have hub {n : ℕ} {u : List Bool} (hu : u ∈ (uniformBits n).eval.support) : u.length = n := by
    rwa [eval_uniformBits, mem_support_uniformList_iff] at hu
  have haff {N : ℕ} {rev : List (ℕ × Bool)} {r : List Bool}
      (hr : r ∈ (sampleAffWord N rev).eval.support) : r.length = N := by
    simp only [sampleAffWord, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
    obtain ⟨_, _, rfl⟩ := hr
    exact length_completeAff N rev _
  dsimp only [simReadCipherCorruptRecvWord]
  refine allSupp_ite ?_ (allSupp_ite ?_ (allSupp_ite ?_ ?_))
  · refine allSupp_sample_bind fun ct0 h0 => allSupp_sample_bind fun ct1 h1 => allSupp_pure ?_
    exact simStepOK_freshCipher hs0 hs1 (hub h0) (hub h1) <|
      (simStateLen_setExtracted_none_le _).trans
        ((simStateLen_setSentCipher_le s _).trans (by omega))
  · refine allSupp_bind fun m0 => allSupp_sample_bind fun r0 hr0 =>
      allSupp_sample_bind fun ct1 h1 => allSupp_pure ?_
    have hr := haff hr0
    let c0 : StringOTCipher :=
      ⟨seed0, seed1, maskMsg false (len κ) (stringOTHashInput len κ) m0 seed0 r0, ct1⟩
    refine simStepOK_freshCipher hs0 hs1 (length_maskMsg ..) (hub h1) ?_
    have h1 := simStateLen_setExtracted_some_le (s.setSentCipher c0) false r0
    have h2 := simStateLen_setSentCipher_le s c0
    dsimp only [c0] at h1 h2
    omega
  · refine allSupp_bind fun m1 => allSupp_sample_bind fun r1 hr1 =>
      allSupp_sample_bind fun ct0 h0 => allSupp_pure ?_
    have hr := haff hr1
    let c1 : StringOTCipher :=
      ⟨seed0, seed1, ct0, maskMsg true (len κ) (stringOTHashInput len κ) m1 seed1 r1⟩
    refine simStepOK_freshCipher hs0 hs1 (hub h0) (length_maskMsg ..) ?_
    have h1 := simStateLen_setExtracted_some_le (s.setSentCipher c1) true r1
    have h2 := simStateLen_setSentCipher_le s c1
    dsimp only [c1] at h1 h2
    omega
  · refine allSupp_sample_bind fun ct0 h0 => allSupp_sample_bind fun ct1 h1 => allSupp_pure ?_
    exact simStepOK_freshCipher hs0 hs1 (hub h0) (hub h1) <|
      (simStateLen_setSentCipher_le s _).trans (by omega)

private theorem bounds_simReadCipherWord (len : ℕ → ℕ) (κ qLen : ℕ) (C : Finset (Fin 2))
    (s : StringOTSimWordState) :
    AllSupp (SimStepOK len κ qLen s) (simReadCipherWord len κ C s) := by
  have hub {n : ℕ} {u : List Bool} (hu : u ∈ (uniformBits n).eval.support) : u.length = n := by
    rwa [eval_uniformBits, mem_support_uniformList_iff] at hu
  have hcn := length_routedReply_le_16 (.inr (.inl (.cipher none))) trivial
  dsimp only [simReadCipherWord]
  refine allSupp_ite (allSupp_pure (simStepOK_const hcn)) <| allSupp_bind fun _ =>
    allSupp_ite (allSupp_pure (simStepOK_const hcn)) <|
      allSupp_sample_bind fun s0 hs0 => allSupp_sample_bind fun s1 hs1 =>
        allSupp_ite ?_ (bounds_simReadCipherCorruptRecvWord len κ qLen (hub hs0) (hub hs1) s)
  refine allSupp_sample_bind fun ct0 h0 => allSupp_sample_bind fun ct1 h1 => allSupp_pure ?_
  exact simStepOK_freshCipher (hub hs0) (hub hs1) (hub h0) (hub h1) <|
    (simStateLen_setSentCipher_le s _).trans (by omega)

private theorem simStepOK_flags {len : ℕ → ℕ} {κ qLen : ℕ} (s : StringOTSimWordState)
    {r : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR}
    (hr : (stringOTRoutedNetPort.reply r).length ≤ 16) (rf oa idf iaf : Bool) :
    SimStepOK len κ qLen s (r, ({ s with
      recvFromSent := rf, outerAborted := oa, idealDelivered := idf, idealAborted := iaf } :
      StringOTSimWordState)) :=
  ⟨le_simReplyBound hr, by
    rw [length_encStringOTSimWordState, length_encStringOTSimWordState]
    exact Nat.le_add_right _ _⟩

private theorem bounds_simDeliverCipherWord (len : ℕ → ℕ) (κ qLen : ℕ) (C : Finset (Fin 2))
    (s : StringOTSimWordState) :
    AllSupp (SimStepOK len κ qLen s) (simDeliverCipherWord len κ C s) := by
  have hack := length_routedReply_le_16 (.inr (.inl .ack)) trivial
  have hok (id : Bool) :=
    simStepOK_flags (len := len) (κ := κ) (qLen := qLen) s hack true
      s.outerAborted id s.idealAborted
  dsimp only [simDeliverCipherWord]
  exact allSupp_ite (allSupp_ite (allSupp_ite (allSupp_bind fun _ => allSupp_pure (hok true))
    (allSupp_pure (hok s.idealDelivered))) (allSupp_pure (simStepOK_const hack)))
    (allSupp_pure (simStepOK_const hack))

private theorem bounds_simDeliverSubCorruptRecvWord (len : ℕ → ℕ) (κ qLen sid : ℕ)
    (hsid : (encNat sid).length ≤ qLen) (s : StringOTSimWordState) :
    AllSupp (SimStepOK len κ qLen s) (simDeliverSubCorruptRecvWord len κ sid s) := by
  have hack := length_routedReply_le_16 (.inr (.inr (.inr .ack))) trivial
  let setBit (b bit : Bool) : StringOTSimWordState :=
    let st1 := s.recordRev b sid bit
    { st1 with sub := (sid, { st1.subAt sid with senderMsgs := some ⟨bit, bit⟩, delivered := true })
      :: st1.sub }
  have hset (b bit : Bool) : simStateLen (setBit b bit) ≤
      simStateLen s + 16 * (encNat sid).length + 96 := by
    have h1 := simStateLen_cons_sub_le (s.recordRev b sid bit) sid
      { (s.recordRev b sid bit).subAt sid with senderMsgs := some ⟨bit, bit⟩, delivered := true }
    have h2 := simStateLen_recordRev_le s b sid bit
    dsimp only [setBit] at h1 ⊢
    omega
  have hok (b bit : Bool) : SimStepOK len κ qLen s (.inr (.inr (.inr .ack)), setBit b bit) := by
    have h := hset b bit
    dsimp only [SimStepOK, simReplyBound, simStepGrowth]
    omega
  dsimp only [simDeliverSubCorruptRecvWord, simDeliverSubCorruptRecvSomeWord,
    simDeliverSubCorruptRecvNoneExtWord, simDeliverSubCorruptRecvSetBit]
  cases (s.subAt sid).receiverChoice with
  | none => exact allSupp_pure (simStepOK_const hack)
  | some b =>
    refine allSupp_bind fun _ => allSupp_ite (allSupp_pure (simStepOK_const hack)) ?_
    cases s.sentCipher with
    | none => exact allSupp_sample_bind fun bit _ => allSupp_pure (hok b bit)
    | some c =>
      rcases s.extracted with _ | ⟨_, r_ext⟩
      · refine allSupp_ite (allSupp_sample_bind fun bit _ => allSupp_pure (hok b bit)) <|
          allSupp_bind fun mb => allSupp_ite ?_ (allSupp_pure (simStepOK_const hack))
        refine allSupp_sample_bind fun rb hrb => allSupp_pure ?_
        have hlen : rb.length = stringOTCount len κ := by
          simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hrb
          obtain ⟨_, _, rfl⟩ := hrb
          exact length_completeFib ..
        have h1 := simStateLen_setExtracted_some_le (setBit b (rb.getD sid false)) b rb
        have h2 := hset b (rb.getD sid false)
        dsimp only [SimStepOK, simReplyBound, simStepGrowth, setBit] at h1 h2 ⊢
        omega
      · exact allSupp_ite (allSupp_pure (hok b (r_ext.getD sid false)))
          (allSupp_sample_bind fun bit _ => allSupp_pure (hok b bit))

private theorem bounds_simDeliverSubWord (len : ℕ → ℕ) (κ qLen : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (hsid : (encNat sid).length ≤ qLen) (s : StringOTSimWordState) :
    AllSupp (SimStepOK len κ qLen s) (simDeliverSubWord len κ C sid s) := by
  have hack := length_routedReply_le_16 (.inr (.inr (.inr .ack))) trivial
  have hsub (idFlag : Bool) :=
    simStepOK_cons_sub (len := len) (κ := κ) hsid s hack
      { s.subAt sid with delivered := true } idFlag s.idealAborted
  dsimp only [simDeliverSubWord]
  refine allSupp_ite (allSupp_pure (simStepOK_const hack)) <| allSupp_ite ?_
    (allSupp_ite (allSupp_pure (hsub s.idealDelivered)) (allSupp_pure (simStepOK_const hack)))
  refine allSupp_ite (allSupp_ite (allSupp_ite (allSupp_pure (hsub s.idealDelivered))
    (allSupp_pure (simStepOK_const hack))) ?_)
    (allSupp_ite (bounds_simDeliverSubCorruptRecvWord len κ qLen sid hsid s) ?_)
  · refine allSupp_ite (allSupp_pure (simStepOK_const hack)) <| allSupp_bind fun _ =>
      allSupp_ite (allSupp_pure (simStepOK_const hack)) <|
        allSupp_ite ?_ (allSupp_pure (hsub s.idealDelivered))
    cases ({ s with sub := (sid, { s.subAt sid with delivered := true }) :: s.sub } :
        StringOTSimWordState).effectiveRecvCipher with
    | none => exact allSupp_pure (hsub s.idealDelivered)
    | some _ => exact allSupp_bind fun _ => allSupp_bind fun _ => allSupp_pure (hsub true)
  · refine allSupp_bind fun _ => allSupp_ite ?_ (allSupp_pure (simStepOK_const hack))
    exact allSupp_ite (allSupp_bind fun _ => allSupp_pure (hsub true))
      (allSupp_pure (hsub s.idealDelivered))

private theorem simStepOK_setRecvCipher {len : ℕ → ℕ} {κ : ℕ} (s : StringOTSimWordState)
    (c : StringOTCipher) (idFlag : Bool) :
    SimStepOK len κ (stringOTRoutedNetPort.query (.inr (.outer (.corruptCipher c)))).length s
      (.inr (.inl .ack), ({ s with
        recvCipher := some c, recvFromSent := false, idealDelivered := idFlag } :
        StringOTSimWordState)) := by
  have hack := length_routedReply_le_16 (.inr (.inl .ack)) trivial
  have hcq := length_cipher_le_routedQuery_corruptCipher c
  have h1 := simStateLen_setRecvCipher_le s c
  dsimp only [SimStepOK, simReplyBound, simStepGrowth]
  rw [length_encStringOTSimWordState] at h1 ⊢
  dsimp only at h1 ⊢
  omega

/-- Joint per-activation reply-length and additive encoded-state growth bound for `simHandleWord`
from arbitrary decoded states `s : StringOTSimWordState`. -/
theorem bounds_simHandleWord (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ) (s : StringOTSimWordState) :
    ∀ y ∈ OracleComp.support (simHandleWord len κ C q s),
      (stringOTRoutedNetPort.reply y.1).length ≤ simReplyBound len κ ∧
        simStateLen y.2 ≤
          simStateLen s + simStepGrowth len κ (stringOTRoutedNetPort.query q).length := by
  have hconst (r : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      (hr : (stringOTRoutedNetPort.reply r).length ≤ 16) :
      AllSupp (SimStepOK len κ (stringOTRoutedNetPort.query q).length s) (pure (r, s)) :=
    allSupp_pure (simStepOK_const hr)
  rcases q with _ | (⟨⟩ | ⟨⟩ | c | ⟨⟩) | ⟨sid, ⟨i, x⟩ | (⟨⟩ | ⟨⟩ | ⟨⟩)⟩
  · exact hconst _ (length_routedReply_le_16 (.inl none) trivial)
  · exact bounds_simReadCipherWord len κ _ C s
  · exact bounds_simDeliverCipherWord len κ _ C s
  · exact allSupp_ite
      (allSupp_ite
        (allSupp_bind fun _ => allSupp_bind fun _ =>
          allSupp_pure (simStepOK_setRecvCipher s c true))
        (allSupp_pure (simStepOK_setRecvCipher s c s.idealDelivered)))
      (hconst _ (length_routedReply_le_16 (.inr (.inl .ack)) trivial))
  · have hack := length_routedReply_le_16 (.inr (.inl .ack)) trivial
    have hab (ia : Bool) := simStepOK_flags (len := len) (κ := κ)
      (qLen := (stringOTRoutedNetPort.query (.inr (.outer .abort))).length)
      s hack s.recvFromSent true s.idealDelivered ia
    exact allSupp_ite (hconst _ hack) <| allSupp_ite (hconst _ hack) <|
      allSupp_ite (allSupp_bind fun _ => allSupp_pure (hab true))
        (allSupp_pure (hab s.idealAborted))
  · exact allSupp_ite (allSupp_pure (simStepOK_cons_sub (length_sid_le_routedQuery_sub sid _) s
        (length_routedReply_le_16 (.inr (.inr (.inl _))) trivial)
        (fotBoolInput i x (s.subAt sid)).2 s.idealDelivered s.idealAborted))
      (hconst _ (length_routedReply_le_16 (.inr (.inr (.inl none))) trivial))
  · exact allSupp_ite
      (allSupp_bind fun _ => hconst _ (length_routedReply_le_16 (.inr (.inr (.inr _))) trivial))
      (hconst _ (length_routedReply_le_16 (.inr (.inr (.inr _))) trivial))
  · exact bounds_simDeliverSubWord len κ _ C sid
      (length_sid_le_routedQuery_sub sid (.inr .deliver)) s
  · have hack := length_routedReply_le_16 (.inr (.inr (.inr .ack))) trivial
    have hab (ia : Bool) := simStepOK_cons_sub (len := len) (κ := κ)
      (length_sid_le_routedQuery_sub sid (.inr .abort)) s hack
      { s.subAt sid with aborted := true } s.idealDelivered ia
    exact allSupp_ite (hconst _ hack) <|
      allSupp_ite (allSupp_bind fun _ => allSupp_pure (hab true))
        (allSupp_pure (hab s.idealAborted))

/-! ### Per-activation ideal request-cost bounds -/

private abbrev idealCost := (WordInterface.net fotFixedLenIdealNetPort).requestCost

private theorem isCostBounded_idealQuery {α : Type}
    (q : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    {k : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply → ProbOracleComp IdealNetSpec α}
    (b B : ℕ) (hk : ∀ r, OracleComp.IsCostBounded idealCost (k r) b)
    (hB : (fotFixedLenIdealNetPort.query q).length + 1 + b ≤ B) :
    OracleComp.IsCostBounded idealCost (ProbOracleComp.query (spec := IdealNetSpec) q >>= k) B :=
  ((OracleComp.IsCostBounded.query (cost := idealCost) (Sum.inr q)).bind hk).mono
    (by simpa only [idealCost, WordInterface.requestCost, WordInterface.net, Sum.elim_inr] using hB)

private theorem isCostBounded_sampleBind {α β : Type} (p : ProbComp α)
    {k : α → ProbOracleComp IdealNetSpec β} {B : ℕ}
    (hk : ∀ a, OracleComp.IsCostBounded idealCost (k a) B) :
    OracleComp.IsCostBounded idealCost (ProbOracleComp.sample (spec := IdealNetSpec) p >>= k) B :=
  ((ProbOracleComp.isCostBounded_sample (fun q => (fotFixedLenIdealNetPort.query q).length + 1)
    p).bind hk).mono (by omega)

private theorem isCostBounded_ite {α : Type} {c : Prop} [Decidable c]
    {t e : ProbOracleComp IdealNetSpec α} {B : ℕ}
    (ht : OracleComp.IsCostBounded idealCost t B) (he : OracleComp.IsCostBounded idealCost e B) :
    OracleComp.IsCostBounded idealCost (if c then t else e) B := by
  split_ifs
  · exact ht
  · exact he

private theorem isCostBounded_queryIdealStatus :
    OracleComp.IsCostBounded idealCost queryIdealStatus 2 :=
  isCostBounded_idealQuery (.inr .query) 0 2
    (fun r => by rcases r with _ | (_ | _) <;> exact .pure _ 0) (by decide)

private theorem isCostBounded_extractIdealMsg (b : Bool) :
    OracleComp.IsCostBounded idealCost (extractIdealMsg b) 18 :=
  isCostBounded_idealQuery (.inl (1, .choose b)) 10 18
    (fun _ => isCostBounded_idealQuery (.inr .deliver) 6 10
      (fun _ => isCostBounded_idealQuery (.inl (1, .query)) 0 6
        (fun r => by rcases r with (_ | (_ | _)) | _ <;> exact .pure _ 0) (by decide))
      (by decide))
    (by cases b <;> decide)

private theorem length_idealSend_extractMsgs (N l M : ℕ) (s : StringOTSimWordState)
    (c : StringOTCipher) :
    (fotFixedLenIdealNetPort.query (.inl (0, .send (s.extractMsgs N l M c)))).length =
      3 * l + 4 := by
  have hm : (encOTBitsMsgs (s.extractMsgs N l M c)).length = 3 * l + 1 := by
    rw [length_encOTBitsMsgs]
    simp only [StringOTSimWordState.extractMsgs, length_maskMsg]
    omega
  have hi : (encOTBitsInput (.send (s.extractMsgs N l M c))).length = 3 * l + 2 := by
    rw [encOTBitsInput, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    dsimp only [otInputEquiv, Equiv.coe_fn_mk]
    enc_len [hm]
  change (encSum (encProd (encFinEnum (Fin 2)) encOTBitsInput) fotBoolBackPort.query
    (.inl (0, .send (s.extractMsgs N l M c)))).length = _
  enc_len [encFinEnum_fin_apply, hi]

private theorem isCostBounded_sendAndDeliver (N l M : ℕ) (s s' : StringOTSimWordState)
    (c : StringOTCipher) (r : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :
    OracleComp.IsCostBounded idealCost
      (do
        let _ ← ProbOracleComp.query (spec := IdealNetSpec)
          (.inl (0, .send (s.extractMsgs N l M c)))
        let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
        return (r, s')) (3 * l + 10) :=
  isCostBounded_idealQuery (.inl (0, .send (s.extractMsgs N l M c))) 4 (3 * l + 10)
    (fun _ => isCostBounded_idealQuery (.inr .deliver) 0 4 (fun _ => .pure _ 0) (by decide))
    (by
      rw [length_idealSend_extractMsgs]
      omega)

private theorem isCostBounded_simDeliverSubWord (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sid : ℕ) (s : StringOTSimWordState) :
    OracleComp.IsCostBounded idealCost (simDeliverSubWord len κ C sid s) (3 * len κ + 32) := by
  dsimp only [simDeliverSubWord]
  refine isCostBounded_ite (.pure _ _) <|
    isCostBounded_ite ?_ (isCostBounded_ite (.pure _ _) (.pure _ _))
  refine isCostBounded_ite (isCostBounded_ite (isCostBounded_ite (.pure _ _) (.pure _ _)) ?_)
    (isCostBounded_ite ?_ ?_)
  · refine isCostBounded_ite (.pure _ _) <| (isCostBounded_queryIdealStatus.bind fun _ =>
      isCostBounded_ite (.pure _ (3 * len κ + 10))
        (isCostBounded_ite ?_ (.pure _ (3 * len κ + 10)))).mono (by omega)
    cases ({ s with sub := (sid, { s.subAt sid with delivered := true }) :: s.sub } :
        StringOTSimWordState).effectiveRecvCipher with
    | none => exact .pure _ (3 * len κ + 10)
    | some _ => exact isCostBounded_sendAndDeliver ..
  · dsimp only [simDeliverSubCorruptRecvWord, simDeliverSubCorruptRecvSomeWord,
      simDeliverSubCorruptRecvNoneExtWord, simDeliverSubCorruptRecvSetBit]
    cases (s.subAt sid).receiverChoice with
    | none => exact .pure _ _
    | some b =>
      refine (isCostBounded_queryIdealStatus.bind fun _ =>
        isCostBounded_ite (.pure _ 18) ?_).mono (by omega)
      cases s.sentCipher with
      | none => exact isCostBounded_sampleBind unifBool fun _ => .pure _ 18
      | some _ =>
        rcases s.extracted with _ | ⟨_, _⟩
        · exact isCostBounded_ite (isCostBounded_sampleBind unifBool fun _ => .pure _ 18)
            (((isCostBounded_extractIdealMsg b).bind fun _ =>
              isCostBounded_ite (isCostBounded_sampleBind _ fun _ => .pure _ 0)
                (.pure _ 0)).mono (by omega))
        · exact isCostBounded_ite (.pure _ 18)
            (isCostBounded_sampleBind unifBool fun _ => .pure _ 18)
  · exact (isCostBounded_queryIdealStatus.bind fun _ => isCostBounded_ite
      (isCostBounded_ite (isCostBounded_idealQuery (.inr .deliver) 0 4 (fun _ => .pure _ 0)
        (by decide)) (.pure _ 4)) (.pure _ 4)).mono (by omega)

/-- Every activation of `simHandleWord len κ C q s` spends at most `3 * len κ + 32` units of
ideal `requestCost` on `fotFixedLenIdealNetPort`. -/
theorem isCostBounded_simHandleWord (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ) (s : StringOTSimWordState) :
    OracleComp.IsCostBounded (WordInterface.net fotFixedLenIdealNetPort).requestCost
      (simHandleWord len κ C q s) (3 * len κ + 32) := by
  have hcr : ∀ s0 s1,
      OracleComp.IsCostBounded idealCost (simReadCipherCorruptRecvWord len κ s0 s1 s) 18 :=
    fun _ _ => by
      dsimp only [simReadCipherCorruptRecvWord]
      refine isCostBounded_ite ?_ (isCostBounded_ite ?_ (isCostBounded_ite ?_ ?_))
      · exact isCostBounded_sampleBind _ fun _ => isCostBounded_sampleBind _ fun _ => .pure _ _
      · exact ((isCostBounded_extractIdealMsg false).bind fun _ =>
          isCostBounded_sampleBind _ fun _ => isCostBounded_sampleBind _ fun _ => .pure _ 0).mono
          (by omega)
      · exact ((isCostBounded_extractIdealMsg true).bind fun _ =>
          isCostBounded_sampleBind _ fun _ => isCostBounded_sampleBind _ fun _ => .pure _ 0).mono
          (by omega)
      · exact isCostBounded_sampleBind _ fun _ => isCostBounded_sampleBind _ fun _ => .pure _ _
  have hab : ∀ {r : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR}
      {s' : StringOTSimWordState},
      OracleComp.IsCostBounded idealCost
        (ProbOracleComp.query (spec := IdealNetSpec) (.inr .abort) >>= fun _ => pure (r, s'))
        (3 * len κ + 32) :=
    fun {_ _} => (isCostBounded_idealQuery (.inr .abort) 0 4 (fun _ => .pure _ 0)
      (by decide)).mono (by omega)
  rcases q with _ | (⟨⟩ | ⟨⟩ | c | ⟨⟩) | ⟨sid, ⟨i, x⟩ | (⟨⟩ | ⟨⟩ | ⟨⟩)⟩
  · exact .pure _ _
  · dsimp only [simHandleWord, simReadCipherWord]
    exact isCostBounded_ite (.pure _ _) <| (isCostBounded_queryIdealStatus.bind fun _ =>
      isCostBounded_ite (.pure _ 18) <| isCostBounded_sampleBind _ fun s0 =>
        isCostBounded_sampleBind _ fun s1 =>
          isCostBounded_ite (isCostBounded_sampleBind _ fun _ =>
            isCostBounded_sampleBind _ fun _ => .pure _ 18) (hcr s0 s1)).mono (by omega)
  · dsimp only [simHandleWord, simDeliverCipherWord]
    exact isCostBounded_ite (isCostBounded_ite (isCostBounded_ite
      ((isCostBounded_idealQuery (.inr .deliver) 0 4 (fun _ => .pure _ 0)
        (by decide)).mono (by omega))
      (.pure _ _)) (.pure _ _)) (.pure _ _)
  · dsimp only [simHandleWord]
    exact isCostBounded_ite (isCostBounded_ite ((isCostBounded_sendAndDeliver ..).mono (by omega))
      (.pure _ _)) (.pure _ _)
  · dsimp only [simHandleWord]
    exact isCostBounded_ite (.pure _ _) (isCostBounded_ite (.pure _ _)
      (isCostBounded_ite hab (.pure _ _)))
  · dsimp only [simHandleWord]
    exact isCostBounded_ite (.pure _ _) (.pure _ _)
  · dsimp only [simHandleWord]
    exact isCostBounded_ite ((isCostBounded_queryIdealStatus.bind fun _ => .pure _ 0).mono
      (by omega)) (.pure _ _)
  · exact isCostBounded_simDeliverSubWord len κ C sid s
  · dsimp only [simHandleWord]
    exact isCostBounded_ite (.pure _ _) (isCostBounded_ite hab (.pure _ _))

end Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal

end
