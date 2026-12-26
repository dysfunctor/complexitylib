/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificate for `n`-Party Broadcast

The ideal single-sender broadcast functionality `fbc n sender M`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/Broadcast.lean`) is uniform strict PPT over the
word ports `(broadcastPartyPort n d, broadcastBackPort n d)`, for every payload type `M` with a
total polynomial-time decoder `d : Decoder enc`. Taking `d = Decoder.bits` gives broadcast of
bit strings of arbitrary length. The certificate is for `fbc` itself, so `fbc_agreement`,
`fbc_validity` and every realization of `fbc` apply without a transfer step.

## Length-padded state

`IdealFunctionality.PPTCertificate` bounds the additive growth of the encoded state by the request
word alone. Under the field-by-field encoding of `BroadcastState`, the constant-size query
`BroadcastBackQ.finalize` copies `submitted` into `outcome` and so violates every such bound. The
private codec here reserves that space in advance: while `outcome = none` it stores as many zero
bits as the encoding of `submitted` occupies. Finalizing then preserves the encoded length, and
every activation grows the state by at most four times the request length.

## Reply lengths

A `BroadcastInput.poll` or `BroadcastBackQ.poll` reply repeats a stored payload, so no bound in the
security parameter alone holds from every state (`not_isReplyBounded_fbc`). The positive statements
are a bound relative to the current state (`fbc_exists_stepPolyBounded`) and a cap along the
executions of callers with bounded request length (`fbc_repliesFitOn`, `fbc_replyCapOn`).

## Model boundary

All statements concern this library's static-corruption, pull-based word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/PPT.lean`), with a party count `n ≥ 1` that is a fixed constant
rather than a function of the security parameter. No equivalence with interactive Turing machine
UC [Canetti2020] is claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.fbc_isPPT`: `fbc n sender M` is uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.fbc_exists_stepPolyBounded`: some certificate satisfies
  `StepPolyBounded cert 4 1`, the hypothesis of `StepPolyBounded.isPPT_comp`.
* `Cslib.Crypto.Protocols.UC.fbc_repliesFitOn`, `Cslib.Crypto.Protocols.UC.fbc_replyCapOn`: reply
  caps for callers whose requests have bounded length.
* `Cslib.Crypto.Protocols.UC.not_isReplyBounded_fbc`: `Machine.IsReplyBounded` fails for bit-string
  payloads.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: Section 3.2 (polynomial time). The
  word-port strict-PPT model is a library construction.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

variable {n : ℕ} {M : Type} {enc : M ↪ List Bool}

/-! ### Length-padded state codec -/

private abbrev encPartySet (n : ℕ) : Finset (Fin n) ↪ List Bool :=
  (broadcastPartySetEquiv n).toEmbedding.trans (encFinFn n encBool)

private abbrev BroadcastFields (n : ℕ) (M : Type) : Type :=
  Bool × Option M × Option (Option M) × Finset (Fin n)

private abbrev encFields (n : ℕ) (enc : M ↪ List Bool) : BroadcastFields n M ↪ List Bool :=
  encProd encBool (encProd (encSilentOption enc)
    (encProd (encSilentOption (encSilentOption enc)) (encPartySet n)))

private def ofFields (t : BroadcastFields n M) : BroadcastState n M :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

private def toFields (s : BroadcastState n M) : BroadcastFields n M :=
  (s.senderCorrupt, s.submitted, s.outcome, s.delivered)

private abbrev encPadded (n : ℕ) (enc : M ↪ List Bool) :
    Bool × Option M × List Bool × Finset (Fin n) ↪ List Bool :=
  encProd encBool (encProd (encSilentOption enc) (encProd encBits (encPartySet n)))

private def paddedDecoder (n : ℕ) (d : Decoder enc) : Decoder (encPadded n enc) :=
  Decoder.bool.pair ((Decoder.option d).pair (Decoder.bits.pair (broadcastPartySetDecoder n)))

/-- Outcome word; a pending outcome reserves the length of `some sub`. -/
private def encodeOutcome (enc : M ↪ List Bool) (sub : Option M) : Option (Option M) → List Bool
  | none => false :: List.replicate (encSilentOption enc sub).length false
  | some o => true :: encSilentOption enc o

private def decodeOutcome (d : Decoder enc) (w : List Bool) : Option (Option M) :=
  if w.headD false then some ((Decoder.option d).decode w.tail) else none

private theorem decodeOutcome_encode (d : Decoder enc) (sub : Option M) :
    ∀ o, decodeOutcome d (encodeOutcome enc sub o) = o
  | none => rfl
  | some o => congrArg some ((Decoder.option d).decode_enc o)

private def pad (enc : M ↪ List Bool) (s : BroadcastState n M) :
    Bool × Option M × List Bool × Finset (Fin n) :=
  (s.senderCorrupt, s.submitted, encodeOutcome enc s.submitted s.outcome, s.delivered)

private def unpad (d : Decoder enc) (r : Bool × Option M × List Bool × Finset (Fin n)) :
    BroadcastState n M := ⟨r.1, r.2.1, decodeOutcome d r.2.2.1, r.2.2.2⟩

private theorem unpad_pad (d : Decoder enc) (s : BroadcastState n M) :
    unpad d (pad enc s) = s := by
  simp only [unpad, pad, decodeOutcome_encode]

private def encBroadcastState (n : ℕ) (d : Decoder enc) : BroadcastState n M ↪ List Bool :=
  ⟨fun s => encPadded n enc (pad enc s), fun s t h => by
    rw [← unpad_pad d s, (encPadded n enc).injective h, unpad_pad]⟩

private theorem computable_decodeOutcome (d : Decoder enc) :
    ComputableInPolyTime (decodeOutcome d) encBits (encSilentOption (encSilentOption enc)) := by
  have _ := (Decoder.option d).computableInPolyTime
  realize_ppt [decodeOutcome]

private theorem computable_toFields (d : Decoder enc) :
    ComputableInPolyTime toFields (encBroadcastState n d) (encFields n enc) := by
  have _ := computable_decodeOutcome d
  exact ((show ComputableInPolyTime (fun r => (r.1, r.2.1, decodeOutcome d r.2.2.1, r.2.2.2))
    (encPadded n enc) (encFields n enc) by realize_ppt).comp
      (show ComputableInPolyTime (pad enc) (encBroadcastState n d) _ from
        .of_eq fun _ => rfl)).of_enc_eq fun s => by
          dsimp only [Function.comp_apply, pad, toFields]
          rw [decodeOutcome_encode]

private theorem computable_ofFields (d : Decoder enc) :
    ComputableInPolyTime ofFields (encFields n enc) (encBroadcastState n d) :=
  (show ComputableInPolyTime (fun t : BroadcastFields n M =>
      (t.1, t.2.1, if t.2.2.1.isSome then encSilentOption (encSilentOption enc) t.2.2.1
        else [false] ++ List.replicate (encSilentOption enc t.2.1).length false, t.2.2.2))
      (encFields n enc) (encPadded n enc) by realize_ppt).of_enc_eq fun ⟨_, _, o, _⟩ => by
    cases o <;> rfl

private def broadcastStateDecoder (n : ℕ) (d : Decoder enc) : Decoder (encBroadcastState n d) where
  decode w := unpad d ((paddedDecoder n d).decode w)
  decode_enc s := (congrArg _ ((paddedDecoder n d).decode_enc _)).trans (unpad_pad d s)
  computable := by
    have _ := computable_decodeOutcome d
    exact ((computable_ofFields d).comp ((show ComputableInPolyTime
      (fun r => (r.1, r.2.1, decodeOutcome d r.2.2.1, r.2.2.2)) (encPadded n enc) (encFields n enc)
      by realize_ppt).comp (paddedDecoder n d).computableInPolyTime)).exists_degree

/-! ### Polynomial-time transitions -/

/-- Transfer a transition computed on unpadded state fields, with an equal reply word, to the padded
state codec. -/
private theorem computable_step_of_fields {Q R R' : Type} {eQ : Q ↪ List Bool}
    {eR : R ↪ List Bool} {eR' : R' ↪ List Bool} (d : Decoder enc)
    {step : Q × BroadcastState n M → R × BroadcastState n M}
    {stepF : Q × BroadcastFields n M → R' × BroadcastFields n M}
    (h : ComputableInPolyTime stepF (encProd eQ (encFields n enc)) (encProd eR' (encFields n enc)))
    (heq : ∀ q s, eR (step (q, s)).1 = eR' (stepF (q, toFields s)).1 ∧
      (step (q, s)).2 = ofFields (stepF (q, toFields s)).2) :
    ComputableInPolyTime step (encProd eQ (encBroadcastState n d))
      (encProd eR (encBroadcastState n d)) := by
  have _ := computable_toFields (n := n) d
  have _ := computable_ofFields (n := n) d
  refine ((show ComputableInPolyTime (fun r : R' × BroadcastFields n M => (r.1, ofFields r.2))
    (encProd eR' (encFields n enc)) (encProd eR' (encBroadcastState n d)) by realize_ppt).comp
      (h.comp (show ComputableInPolyTime (fun p : Q × BroadcastState n M => (p.1, toFields p.2))
        (encProd eQ (encBroadcastState n d)) (encProd eQ (encFields n enc)) by
          realize_ppt))).of_enc_eq fun ⟨q, s⟩ => ?_
  dsimp only [Function.comp_apply, encProd_apply]
  rw [(heq q s).1, (heq q s).2]

private theorem computable_broadcast_onInput [NeZero n] (sender : Fin n) (d : Decoder enc) :
    ComputableInPolyTime
      (fun p : (Fin n × BroadcastInput M) × BroadcastState n M => p.2.onInput sender p.1.1 p.1.2)
      (encProd (broadcastPartyPort n d).query (encBroadcastState n d))
      (encProd (broadcastPartyPort n d).reply (encBroadcastState n d)) := by
  have _ : ComputableInPolyTime (BroadcastInput.equivOption M) (broadcastInputPort d).query
      (encSilentOption enc) := .of_eq fun _ => rfl
  have h : ComputableInPolyTime (fun p : (Fin n × BroadcastInput M) × BroadcastFields n M =>
      (BroadcastInput.equivOption M p.1.2).elim
        (if p.1.1 ∈ p.2.2.2.2 then p.2.2.2.1 else none, p.2)
        fun m => (none, if p.1.1 = sender ∧ p.2.2.1.isNone ∧ p.2.2.2.1.isNone then
          (p.2.1, some m, p.2.2.2) else p.2))
      (encProd (encProd (encFinEnum (Fin n)) (broadcastInputPort d).query) (encFields n enc))
      (encProd (encSilentOption (encSilentOption enc)) (encFields n enc)) := by
    realize_ppt
  refine computable_step_of_fields d h fun ⟨i, x⟩ s => ?_
  cases x with
  | poll =>
    by_cases hi : i ∈ s.delivered <;>
      simp only [BroadcastState.onInput, BroadcastInput.equivOption, toFields, Equiv.coe_fn_mk,
        Option.elim, hi, ↓reduceIte]
    · exact ⟨by cases s.outcome <;> rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | broadcast m =>
    by_cases h : i = sender ∧ s.submitted.isNone ∧ s.outcome.isNone <;>
      simp only [BroadcastState.onInput, BroadcastInput.equivOption, toFields, Equiv.coe_fn_mk,
        Option.elim, h, ↓reduceIte] <;> exact ⟨rfl, rfl⟩

private theorem computable_broadcast_onBackdoor [NeZero n] (d : Decoder enc) :
    ComputableInPolyTime
      (fun p : BroadcastBackQ n M × BroadcastState n M => p.2.onBackdoor p.1)
      (encProd (broadcastBackPort n d).query (encBroadcastState n d))
      (encProd (broadcastBackPort n d).reply (encBroadcastState n d)) := by
  have _ : ComputableInPolyTime (BroadcastBackQ.equivSum n M) (broadcastBackPort n d).query
      (encSum (encSilentOption (encSilentOption enc)) (encSilentOption (encFinEnum (Fin n)))) :=
    .of_eq fun _ => rfl
  have h : ComputableInPolyTime (fun p : BroadcastBackQ n M × BroadcastFields n M =>
      (BroadcastBackQ.equivSum n M p.1).elim
        (fun q => q.elim
          (none, if !p.2.1 ∧ p.2.2.2.1.isNone ∧ p.2.2.1.isSome then
            (p.2.1, p.2.2.1, some p.2.2.1, p.2.2.2.2) else p.2)
          fun m => (none, if p.2.1 ∧ p.2.2.2.1.isNone then
            (p.2.1, p.2.2.1, some m, p.2.2.2.2) else p.2))
        fun q => q.elim (some p.2.2, p.2)
          fun i => (none, if p.2.2.2.1.isSome then
            (p.2.1, p.2.2.1, p.2.2.2.1, insert i p.2.2.2.2) else p.2))
      (encProd (broadcastBackPort n d).query (encFields n enc))
      (encProd (encSilentOption (encProd (encSilentOption enc)
        (encProd (encSilentOption (encSilentOption enc)) (encPartySet n)))) (encFields n enc)) := by
    realize_ppt
  refine computable_step_of_fields d h fun q s => ?_
  rcases s with ⟨_ | _, _ | m, _ | o, del⟩ <;> cases q <;> exact ⟨rfl, rfl⟩

/-! ### Encoded state and reply lengths -/

private theorem length_encBroadcastState (d : Decoder enc) (s : BroadcastState n M) :
    (encBroadcastState n d s).length = 2 * (encSilentOption enc s.submitted).length +
      2 * (encSilentOption enc (s.outcome.getD s.submitted)).length + 3 * n + 7 := by
  have ho : (encodeOutcome enc s.submitted s.outcome).length =
      (encSilentOption enc (s.outcome.getD s.submitted)).length + 1 := by
    cases s.outcome <;> simp [encodeOutcome]
  have hset := length_broadcastPartySetDecoder s.delivered
  change (encPadded n enc (pad enc s)).length = _
  dsimp only [pad, encPadded, encPartySet]
  enc_len [hset, ho, encBool_apply]

private theorem length_partyReply_le [NeZero n] (d : Decoder enc) (sender i : Fin n)
    (x : BroadcastInput M) (s : BroadcastState n M) :
    ((broadcastPartyPort n d).reply (s.onInput sender i x).1).length ≤
      (encSilentOption enc (s.outcome.getD none)).length + 1 := by
  cases x <;> dsimp only [BroadcastState.onInput] <;> split_ifs <;> try exact Nat.zero_le _
  rcases s.outcome with _ | o
  · exact Nat.zero_le _
  · exact Nat.le_refl (true :: encSilentOption enc o).length

private theorem length_backReply_le [NeZero n] (d : Decoder enc) (q : BroadcastBackQ n M)
    (s : BroadcastState n M) :
    ((broadcastBackPort n d).reply (s.onBackdoor q).1).length ≤
      2 * (encSilentOption enc s.submitted).length +
        2 * (encSilentOption enc (s.outcome.getD none)).length + 3 * n + 5 := by
  cases q with
  | poll =>
    have hset := length_broadcastPartySetDecoder s.delivered
    change (encSilentOption (encProd (encSilentOption enc) (encProd
      (encSilentOption (encSilentOption enc)) (encPartySet n)))
        (some (s.submitted, s.outcome, s.delivered))).length ≤ _
    cases s.outcome <;> enc_len [hset, Option.getD_some]
  | finalize =>
    dsimp only [BroadcastState.onBackdoor]
    split <;> try split_ifs
    all_goals exact Nat.zero_le _
  | corruptBroadcast _ | deliver _ =>
    dsimp only [BroadcastState.onBackdoor]
    split_ifs <;> exact Nat.zero_le _

private theorem length_query_broadcast [NeZero n] (d : Decoder enc) (i : Fin n) (m : M) :
    ((broadcastPartyPort n d).query (i, .broadcast m)).length =
      2 * i.val + 1 + (encSilentOption enc (some m)).length := by
  change (encProd (encFinEnum (Fin n)) (encSilentOption enc) (i, some m)).length = _
  enc_len [encFinEnum_fin_apply]

private theorem length_query_corruptBroadcast [NeZero n] (d : Decoder enc) (m : Option M) :
    ((broadcastBackPort n d).query (.corruptBroadcast m)).length =
      (encSilentOption enc m).length + 2 := rfl

private theorem length_onInput_le [NeZero n] (d : Decoder enc) (sender i : Fin n)
    (x : BroadcastInput M) (s : BroadcastState n M) :
    (encBroadcastState n d (s.onInput sender i x).2).length ≤
      (encBroadcastState n d s).length + 4 * ((broadcastPartyPort n d).query (i, x)).length := by
  cases x <;> dsimp only [BroadcastState.onInput] <;> split_ifs with h <;>
    try exact Nat.le_add_right _ _
  rw [length_encBroadcastState, length_encBroadcastState, length_query_broadcast,
    Option.isNone_iff_eq_none.mp h.2.1, Option.isNone_iff_eq_none.mp h.2.2]
  dsimp only [Option.getD_none]
  omega

private theorem length_onBackdoor_le [NeZero n] (d : Decoder enc) (q : BroadcastBackQ n M)
    (s : BroadcastState n M) :
    (encBroadcastState n d (s.onBackdoor q).2).length ≤
      (encBroadcastState n d s).length + 4 * ((broadcastBackPort n d).query q).length := by
  cases q with
  | poll => exact Nat.le_add_right _ _
  | finalize =>
    dsimp only [BroadcastState.onBackdoor]
    split
    · next m hm =>
      split_ifs with h
      · rw [length_encBroadcastState, length_encBroadcastState, hm,
          Option.isNone_iff_eq_none.mp h.2]
        exact Nat.le_add_right _ _
      · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
  | corruptBroadcast m =>
    dsimp only [BroadcastState.onBackdoor]
    split_ifs
    · rw [length_encBroadcastState, length_encBroadcastState, length_query_corruptBroadcast]
      dsimp only [Option.getD_some]
      omega
    · exact Nat.le_add_right _ _
  | deliver i =>
    dsimp only [BroadcastState.onBackdoor]
    split_ifs
    · rw [length_encBroadcastState, length_encBroadcastState]
      exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _

private theorem length_outcome_le (d : Decoder enc) (s : BroadcastState n M) :
    2 * (encSilentOption enc s.submitted).length +
      2 * (encSilentOption enc (s.outcome.getD none)).length + 3 * n + 7 ≤
        (encBroadcastState n d s).length := by
  rw [length_encBroadcastState]
  cases s.outcome <;> enc_len [Option.getD_none, Option.getD_some]

/-! ### Strict-PPT certificate and per-step bound -/

private def fbcCert [NeZero n] (sender : Fin n) (d : Decoder enc) :
    (fbc n sender M).PPTCertificate (broadcastPartyPort n d) (broadcastBackPort n d) where
  stateCodec := WordCodec.ofDecoder (broadcastStateDecoder n d)
  init := by
    have _ := computable_ofFields (n := n) d
    have h : ComputableInPolyTime (fun p : ℕ × Finset (Fin n) =>
        ofFields (decide (sender ∈ p.2), (none : Option M), none, ∅))
        (encProd encUnary (encFinite (Finset (Fin n)))) (encBroadcastState n d) := by realize_ppt
    exact (isPPTOn_iff_encoded.mp h.isPPTOn).congr fun _ => rfl
  onInput := IdealFunctionality.wordStep_isPPTOn (broadcastStateDecoder n d) _
    (fun q : Fin n × BroadcastInput M => (fbc n sender M).onInput q.1 q.2) (fun _ _ => rfl)
    (computable_broadcast_onInput sender d)
  onBackdoor := IdealFunctionality.wordStep_isPPTOn (broadcastStateDecoder n d) _
    (fbc n sender M).onBackdoor (fun _ _ => rfl) (computable_broadcast_onBackdoor d)
  normalize := (broadcastStateDecoder n d).computableInPolyTime.encoding_comp
  growth req := 4 * (((broadcastPartyPort n d).query
      ((broadcastPartyPort n d).queryDecoder.decode req)).length +
    ((broadcastBackPort n d).query ((broadcastBackPort n d).queryDecoder.decode req)).length)
  growth_poly := (PolyBounded.const 4).mul
    ((broadcastPartyPort n d).queryDecoder.computableInPolyTime.polyBounded_length.add
      (broadcastBackPort n d).queryDecoder.computableInPolyTime.polyBounded_length)
  preserve_onInput req s result hres := by
    simp only [fbc, StateT.run, ProbComp.eval_pure] at hres
    obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
    exact (length_onInput_le d sender _ _ s).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)) _)
  preserve_onBackdoor req s result hres := by
    simp only [fbc, StateT.run, ProbComp.eval_pure] at hres
    obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
    exact (length_onBackdoor_le d _ s).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.le_add_left _ _)) _)

/-- In the static-corruption word-port UC model, `fbc n sender M` is uniform strict PPT for every
fixed `n ≥ 1`, every sender, and every payload type with a total polynomial-time decoder. -/
theorem fbc_isPPT [NeZero n] (sender : Fin n) (d : Decoder enc) :
    (fbc n sender M).IsPPT (broadcastPartyPort n d) (broadcastBackPort n d) :=
  ⟨fbcCert sender d⟩

/-- `(fbc n sender M).toProtocol` has a certificate under which every reply and every next encoded
state exceed the current encoded state by at most `4 * (|request| + 1)` bits. -/
theorem fbc_exists_stepPolyBounded [NeZero n] (sender : Fin n) (d : Decoder enc) :
    ∃ cert : PPTCertificate (fbc n sender M).toProtocol WordInterface.empty
      (WordInterface.protocol (broadcastPartyPort n d) (broadcastBackPort n d)),
      StepPolyBounded cert 4 1 := by
  refine ⟨(fbcCert sender d).toProtocol, fun p q (s : BroadcastState n M) y hy => ?_⟩
  have hlen := length_outcome_le d s
  rcases q with ⟨i, x⟩ | bq <;>
    dsimp only [IdealFunctionality.toProtocol, fbc, StateT.run] at hy <;>
    rw [ProbOracleComp.sample_pure] at hy <;>
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy <;>
    rw [Nat.pow_one, Nat.mul_succ]
  · refine ⟨((length_partyReply_le d sender i x s).trans ?_).trans (Nat.le_add_right _ _),
      (length_onInput_le d sender i x s).trans (Nat.add_le_add_left (Nat.le_add_right _ 4) _)⟩
    exact le_trans (by omega) hlen
  · refine ⟨((length_backReply_le d bq s).trans ?_).trans (Nat.le_add_right _ _),
      (length_onBackdoor_le d bq s).trans (Nat.add_le_add_left (Nat.le_add_right _ 4) _)⟩
    exact le_trans (by omega) hlen

/-- `fbc` over bit-string payloads is not `Machine.IsReplyBounded`: after the sender submits a word
longer than any candidate bound, `BroadcastBackQ.poll` returns that word. -/
theorem not_isReplyBounded_fbc [NeZero n] (sender : Fin n) :
    ¬ Machine.IsReplyBounded (fbc n sender (List Bool)).toProtocol WordInterface.empty
      (WordInterface.protocol (broadcastPartyPort n .bits) (broadcastBackPort n .bits)) := by
  rintro ⟨bound, -, hle⟩
  let p : PPTParam n := ⟨0, 0, ∅⟩
  let w : List Bool := List.replicate (bound p) true
  let s : BroadcastState n (List Bool) := { senderCorrupt := false, submitted := some w }
  have h := hle p (.inr .poll) s (.status (some w) none ∅, s) (by
    dsimp only [IdealFunctionality.toProtocol, fbc, StateT.run]
    rw [ProbOracleComp.sample_pure, ProbOracleComp.lowerWith_pure]
    exact Set.mem_singleton _)
  change ((broadcastBackPort n .bits).reply (.status (some w) none ∅)).length ≤ bound p at h
  change (encSilentOption (encProd (encSilentOption encBits) _) (some (some w, none, ∅))).length ≤
    bound p at h
  enc_len [w] at h

/-! ### Reply caps for callers with bounded requests -/

private theorem payload_onInput_le [NeZero n] (d : Decoder enc) (sender i : Fin n)
    (x : BroadcastInput M) (s : BroadcastState n M) {B : ℕ}
    (hq : ((broadcastPartyPort n d).query (i, x)).length ≤ B)
    (hsub : (encSilentOption enc s.submitted).length ≤ B) :
    (encSilentOption enc (s.onInput sender i x).2.submitted).length ≤ B := by
  cases x <;> dsimp only [BroadcastState.onInput] <;> split_ifs <;> try exact hsub
  rw [length_query_broadcast] at hq
  exact (Nat.le_add_left _ _).trans hq

private theorem payload_onBackdoor_le [NeZero n] (d : Decoder enc) (q : BroadcastBackQ n M)
    (s : BroadcastState n M) {B : ℕ} (hq : ((broadcastBackPort n d).query q).length ≤ B)
    (hsub : (encSilentOption enc s.submitted).length ≤ B)
    (hout : (encSilentOption enc (s.outcome.getD none)).length ≤ B) :
    (encSilentOption enc ((s.onBackdoor q).2.outcome.getD none)).length ≤ B := by
  cases q with
  | poll => exact hout
  | finalize =>
    dsimp only [BroadcastState.onBackdoor]
    split
    · next m hm =>
      split_ifs
      · exact hm ▸ hsub
      · exact hout
    · exact hout
  | corruptBroadcast m =>
    dsimp only [BroadcastState.onBackdoor]
    split_ifs
    · exact (Nat.le_add_right _ 2).trans hq
    · exact hout
  | deliver _ =>
    dsimp only [BroadcastState.onBackdoor]
    split_ifs <;> exact hout

/-- Against a caller whose requests all have length at most `B`, from a state whose stored payloads
also encode in at most `B` bits, every reply of `fbc` has length at most `4 * B + 3 * n + 5`. Both
state hypotheses hold trivially in the initial state. -/
theorem fbc_repliesFitOn [NeZero n] (sender : Fin n) (d : Decoder enc) (κ b B : ℕ)
    (C : Finset (Fin n)) {α σ : Type}
    (oracle : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool))
    (prog : ProbOracleComp (protocolSpec n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M)) α)
    (hprog : prog.QueriesSatisfy fun q => ((WordInterface.protocol (broadcastPartyPort n d)
      (broadcastBackPort n d)).request q).length ≤ B)
    (s : BroadcastState n M) (hsub : (encSilentOption enc s.submitted).length ≤ B)
    (hout : (encSilentOption enc (s.outcome.getD none)).length ≤ B) (t : σ) :
    RepliesFitOn ((fbc n sender M).toProtocol κ C) WordInterface.empty
      (WordInterface.protocol (broadcastPartyPort n d) (broadcastBackPort n d)) b
      (4 * B + 3 * n + 5) oracle prog s t := by
  let m := (fbc n sender M).toProtocol κ C
  induction prog generalizing s t with
  | pure a => exact .pure (m := m) a s t
  | liftBind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
    rcases q with k | (⟨i, x⟩ | bq)
    · exact .coin fun a => ih a (hcont a) s hsub hout t
    · have hlen := (length_partyReply_le d sender i x s).trans
        (show _ ≤ 4 * B + 3 * n + 5 by omega)
      refine .query_of_run_eq_pure (m := m) (Sum.inl (i, x)) s (s.onInput sender i x).2
        (ProbOracleComp.sample_pure _) hlen
        (ih _ (hcont _) _ (payload_onInput_le d sender i x s hq hsub) ?_ t)
      rwa [BroadcastState.onInput_outcome_eq]
    · have hlen := (length_backReply_le d bq s).trans
        (show _ ≤ 4 * B + 3 * n + 5 by omega)
      refine .query_of_run_eq_pure (m := m) (Sum.inr bq) s (s.onBackdoor bq).2
        (ProbOracleComp.sample_pure _) hlen
        (ih _ (hcont _) _ ?_ (payload_onBackdoor_le d bq s hq hsub hout) t)
      rwa [BroadcastState.onBackdoor_submitted_eq]

/-- A caller whose requests have length at most `B`, for a polynomial-time computable `B`, has a
reachable reply cap against `fbc` under every static corruption set. -/
theorem fbc_replyCapOn [NeZero n] (sender : Fin n) (d : Decoder enc) (C : Finset (Fin n))
    {Z : ℕ → List Bool → ProbOracleComp (protocolSpec n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M)) Bool}
    {B : EnvParam → ℕ} (hB : ComputableInPolyTime B encEnvParam encUnary)
    (hZ : ∀ e : EnvParam, (Z e.secParam e.aux).QueriesSatisfy fun q =>
      ((WordInterface.protocol (broadcastPartyPort n d) (broadcastBackPort n d)).request q).length ≤
        B e) :
    Computational.ReplyCapOn (fbc n sender M).toProtocol WordInterface.empty
      (WordInterface.protocol (broadcastPartyPort n d) (broadcastBackPort n d)) C Z := by
  refine ⟨fun e => 4 * B e + 3 * n + 5, by realize_ppt, fun e _ oracle t s hs => ?_⟩
  simp only [IdealFunctionality.toProtocol, fbc, ProbComp.eval_pure] at hs
  obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := s)).mp hs
  exact fbc_repliesFitOn sender d _ _ _ C oracle _ (hZ e) _ (Nat.zero_le _) (Nat.zero_le _) t

end Cslib.Crypto.Protocols.UC

end
