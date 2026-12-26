/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# State Codecs, Layout Polytime, and Loop Oracle-PPT Helpers for `hComMulHybridWord`

Internal proof-support module consumed by `HComMulProtocolWord.NetPPT` and the downstream strict-PPT
certificate for `hComMulWordProtocol` (#1212). Defines total `Decoder` codecs for `MulP0WordState`,
`MulP1WordState`, and `HComMulHybridWordState` (reusing `CheckLoopRes` codecs from
`HComMulSimWord.Ports`, `MulSpec.inBounds` from `HComMulPorts`, shared layout and `lookupMulReq`
certificates from `MulOTWord`, and `OTInput.send` from `Functionality.StringOT.Ports`); proves
polynomial-time certificates for `mulExtCap`, `linY1`, `linA1`, `linY2`, `linA2`, `allNat`,
`p0XorUWord`/`p1XorCWord`/`p1XorVWord`, and reply extractors; and certifies all six recursive
`HComMulProtocol` subroutine loops as uniform strict oracle PPT over
`hetMultiPartyInterface HComMulSimWord.hcomMulSubPartyPort` via
`IsOraclePPTOn.iterateWith_of_bounded_growth`.

## Scope and guarantees

All certificates operate in this library's two-party, static-corruption, pull-based word-port UC
model (`UC.WordInterface`, `UC.PPT`, `UC.PPT.HetMultiSession`). This module covers state codecs,
layout/helper computability, and subroutine-loop oracle-PPT certificates; handler certificates live
in `HComMulProtocolWord.NetPPT`, and the final strict-PPT protocol certificates for
`hComMulHybridWord` and `hComMulWordProtocol` follow downstream under #1212. No equivalence with
interactive Turing machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal.encMulP0WordState`,
  `mulP0WordStateDecoder`, `encMulP1WordState`, `mulP1WordStateDecoder`,
  `encHComMulHybridWordState`, `hcomMulHybridWordStateDecoder`: total framed binary codecs for the
  association-list hybrid states.
* `Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal.mulPartyIface`, `mulLow`: shorthand for
  `hetMultiPartyInterface HComMulSimWord.hcomMulSubPartyPort` and
  `ProbOracleComp.lowerWith mulPartyIface`.

## Main results

* `Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal.computable_mulExtCap`: polynomial-time
  extended capacity schedule.
* `Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal.mulOppt_commitListLoop`,
  `mulOppt_pollCommitsLoop`, `mulOppt_openCheckPairLoop`, `mulOppt_checkRecvLoop`,
  `mulOppt_openB2Loop`, `mulOppt_verifyB2Loop`: uniform strict oracle-PPT certificates for all six
  `HComMulProtocol` loops.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal

open Turing.MultiTapeTM Cslib.Probability Cslib.BitString HComMulSimWord

/-! ### Encoding abbreviations and state / loop-result codecs -/

/-- Framed list encoding of binary slot indices `List ℕ`. -/
abbrev encSlotList : List ℕ ↪ List Bool := encList encNat

/-- Silent-option encoding of `Option HComAndOutput`. -/
abbrev encOptAndOut : Option HComAndOutput ↪ List Bool := encSilentOption encHComAndOutput

/-- Silent-option encoding of `Option (OTOutput (List Bool))`. -/
abbrev encOptOTOut : Option (OTOutput (List Bool)) ↪ List Bool := encSilentOption encOTBitsOutput

/-- Silent-option encoding of `Option MulSpec`. -/
abbrev encOptMulSpec : Option MulSpec ↪ List Bool := encSilentOption encMulSpec

/-- Total framed binary encoding and decoder for `MulP0WordState`. -/
dec_structure encMulP0WordState mulP0WordStateDecoder : MulP0WordState where
  bits : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  req : (Decoder.list (Decoder.nat.pair mulSpecDecoder)),
  rBit : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  otData : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair (Decoder.bits.pair Decoder.bits))),
  chal1Done : (Decoder.list (Decoder.nat.pair Decoder.nat)),
  chal2 : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bits)),
  sessOk : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  beaverD : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  beaverU : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  outShare : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  aborted : (Decoder.list Decoder.nat)

/-- Total framed binary encoding and decoder for `MulP1WordState`. -/
dec_structure encMulP1WordState mulP1WordStateDecoder : MulP1WordState where
  bits : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  req : (Decoder.list (Decoder.nat.pair mulSpecDecoder)),
  choice : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  recvV : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bits)),
  ready0 : (Decoder.list (Decoder.nat.pair Decoder.nat)),
  chal1 : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bits)),
  check1Ok : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  check2Ok : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  beaverE : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  beaverV : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  outShare : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  aborted : (Decoder.list Decoder.nat)

/-- Total framed binary encoding and decoder for `HComMulHybridWordState`. -/
dec_structure encHComMulHybridWordState hcomMulHybridWordStateDecoder :
    HComMulHybridWordState where
  p0 : mulP0WordStateDecoder,
  p1 : mulP1WordStateDecoder

/-- Imported `Fin 2`-channel word interface of `hComMulHybridWord`. -/
noncomputable abbrev mulPartyIface : WordInterface MulPartySpec :=
  hetMultiPartyInterface hcomMulSubPartyPort

/-- Lower a `MulPartySpec` computation to a `Fin 2`-channel word-oracle computation. -/
noncomputable abbrev mulLow {α : Type} (lim : ℕ) (p : ProbOracleComp MulPartySpec α) :
    FunctionOracleComp (Fin 2) α :=
  ProbOracleComp.lowerWith mulPartyIface lim p

/-! ### Parameter-schedule and sub-check linear-opening polytime lemmas -/

/-- `mulExtCap cap` is polynomial-time from unary `κ` to binary `encNat` whenever `cap` is. -/
theorem computable_mulExtCap {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (mulExtCap cap) encUnary encNat :=
  ComputableInPolyTime.binary_add' hcap
    (ComputableInPolyTime.binary_mul' hcap (computable_mulSlotStride_bin .id'))

/-- `linY1` is polynomial-time with binary `c, mId, j` and unary `κ, t`. -/
theorem computable_linY1_with {α : Type} {ea : α ↪ List Bool}
    {c κ mId j t : α → ℕ} {e : α → Bool}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hj : ComputableInPolyTime j ea encNat)
    (ht : ComputableInPolyTime t ea encUnary) (he : ComputableInPolyTime e ea encBool) :
    ComputableInPolyTime (fun x => linY1 (c x) (κ x) (mId x) (j x) (t x) (e x)) ea encSlotList := by
  have ht' := ComputableInPolyTime.unary_to_binary.comp ht
  realize_ppt [linY1]

/-- `linA1` is polynomial-time with binary `c, mId, j` and unary `κ, t`. -/
theorem computable_linA1_with {α : Type} {ea : α ↪ List Bool}
    {c κ mId j t : α → ℕ} {e : α → Bool}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hj : ComputableInPolyTime j ea encNat)
    (ht : ComputableInPolyTime t ea encUnary) (he : ComputableInPolyTime e ea encBool) :
    ComputableInPolyTime (fun x => linA1 (c x) (κ x) (mId x) (j x) (t x) (e x)) ea encSlotList := by
  have ht' := ComputableInPolyTime.unary_to_binary.comp ht
  realize_ppt [linA1]

/-- `linY2` is polynomial-time with binary `c, mId, j` and unary `κ, t`. -/
theorem computable_linY2_with {α : Type} {ea : α ↪ List Bool}
    {c κ mId j t : α → ℕ} {e : α → Bool}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hj : ComputableInPolyTime j ea encNat)
    (ht : ComputableInPolyTime t ea encUnary) (he : ComputableInPolyTime e ea encBool) :
    ComputableInPolyTime (fun x => linY2 (c x) (κ x) (mId x) (j x) (t x) (e x)) ea encSlotList := by
  have ht' := ComputableInPolyTime.unary_to_binary.comp ht
  realize_ppt [linY2]

/-- `linA2` is polynomial-time with binary `c, mId, j` and unary `κ, t`. -/
theorem computable_linA2_with {α : Type} {ea : α ↪ List Bool}
    {c κ mId j t : α → ℕ} {e : α → Bool}
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hj : ComputableInPolyTime j ea encNat)
    (ht : ComputableInPolyTime t ea encUnary) (he : ComputableInPolyTime e ea encBool) :
    ComputableInPolyTime (fun x => linA2 (c x) (κ x) (mId x) (j x) (t x) (e x)) ea encSlotList := by
  have ht' := ComputableInPolyTime.unary_to_binary.comp ht
  realize_ppt [linA2]

/-! ### Boolean folds and reply extractors -/

private theorem foldl_xor_range (f : ℕ → Bool) (k : ℕ) :
    ((List.range k).map f).foldl (· ^^ ·) false = xorRange f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih, xorRange]

private theorem foldl_and_range (f : ℕ → Bool) (k : ℕ) :
    ((List.range k).map f).foldl (· && ·) true = allNat f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih, allNat]

private theorem computable_xorRange_with {α : Type} {ea : α ↪ List Bool}
    {f : α → ℕ → Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k ea encUnary)
    (hf : ComputableInPolyTime (fun p : α × ℕ => f p.1 p.2) (encProd ea encNat) encBool) :
    ComputableInPolyTime (fun a => xorRange (f a) (k a)) ea encBool :=
  (ComputableInPolyTime.bitsFoldlWithInput (· ^^ ·)
    (ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range_binary' hk) hf)
    (.const false)).of_enc_eq fun a => congrArg encBool (foldl_xor_range (f a) (k a)).symm

/-- `allNat` over a unary count and binary-indexed predicate is polynomial-time. -/
theorem computable_allNat_with {α : Type} {ea : α ↪ List Bool}
    {f : α → ℕ → Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k ea encUnary)
    (hf : ComputableInPolyTime (fun p : α × ℕ => f p.1 p.2) (encProd ea encNat) encBool) :
    ComputableInPolyTime (fun a => allNat (f a) (k a)) ea encBool :=
  (ComputableInPolyTime.bitsFoldlWithInput (· && ·)
    (ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range_binary' hk) hf)
    (.const true)).of_enc_eq fun a => congrArg encBool (foldl_and_range (f a) (k a)).symm

/-- `p0XorUWord` is polynomial-time with binary `mId` and unary `K`. -/
theorem computable_p0XorUWord_with {α : Type} {ea : α ↪ List Bool}
    {p0 : α → MulP0WordState} {mId K : α → ℕ}
    (hp0 : ComputableInPolyTime p0 ea encMulP0WordState)
    (hm : ComputableInPolyTime mId ea encNat) (hK : ComputableInPolyTime K ea encUnary) :
    ComputableInPolyTime (fun a => p0XorUWord (p0 a) (mId a) (K a)) ea encBool := by
  refine computable_xorRange_with hK ?_
  have hl : ComputableInPolyTime (fun q : α × ℕ =>
      ((p0 q.1).otData.lookup (mId q.1, q.2)).getD ([], []))
      (encProd ea encNat) (encProd encBits encBits) := by realize_ppt
  refine (ComputableInPolyTime.bitsGetDWithInput hl.snd' (.const 0) false).of_enc_eq fun q => ?_
  cases (p0 q.1).otData.lookup (mId q.1, q.2) <;> rfl

/-- `p1XorCWord` is polynomial-time with binary `mId` and unary `K`. -/
theorem computable_p1XorCWord_with {α : Type} {ea : α ↪ List Bool}
    {p1 : α → MulP1WordState} {mId K : α → ℕ}
    (hp1 : ComputableInPolyTime p1 ea encMulP1WordState)
    (hm : ComputableInPolyTime mId ea encNat) (hK : ComputableInPolyTime K ea encUnary) :
    ComputableInPolyTime (fun a => p1XorCWord (p1 a) (mId a) (K a)) ea encBool :=
  computable_xorRange_with hK (by realize_ppt)

/-- `p1XorVWord` is polynomial-time with binary `mId` and unary `K`. -/
theorem computable_p1XorVWord_with {α : Type} {ea : α ↪ List Bool}
    {p1 : α → MulP1WordState} {mId K : α → ℕ}
    (hp1 : ComputableInPolyTime p1 ea encMulP1WordState)
    (hm : ComputableInPolyTime mId ea encNat) (hK : ComputableInPolyTime K ea encUnary) :
    ComputableInPolyTime (fun a => p1XorVWord (p1 a) (mId a) (K a)) ea encBool := by
  refine computable_xorRange_with hK ?_
  have hl : ComputableInPolyTime (fun q : α × ℕ =>
      ((p1 q.1).recvV.lookup (mId q.1, q.2)).getD [])
      (encProd ea encNat) encBits := by realize_ppt
  refine (ComputableInPolyTime.bitsGetDWithInput hl (.const 0) false).of_enc_eq fun q => ?_
  cases (p1 q.1).recvV.lookup (mId q.1, q.2) <;> rfl

/-- Extract the opened bit from `some (.openedLin _ b)`. -/
@[expose] def andOutOpenedBit : Option HComAndOutput → Option Bool
  | some (.openedLin _ b) => some b
  | _ => none

/-- Test whether an optional `HComAndOutput` is `some .aborted`. -/
@[expose] def andOutIsAborted : Option HComAndOutput → Bool
  | some .aborted => true
  | _ => false

/-- Extract the delivered bit string from `some (.delivered bs)`. -/
@[expose] def otOutDelivered : Option (OTOutput (List Bool)) → Option (List Bool)
  | some (.delivered bs) => some bs
  | _ => none

/-- Test whether an optional `OTOutput (List Bool)` is `some .aborted`. -/
@[expose] def otOutIsAborted : Option (OTOutput (List Bool)) → Bool
  | some .aborted => true
  | _ => false

/-- Tag of `CheckLoopRes`: `0 = waiting`, `1 = passed`, `2 = failed`. -/
@[expose] def checkResTag : CheckLoopRes → Fin 3
  | .waiting => 0
  | .passed _ => 1
  | .failed => 2

/-- Payload of `CheckLoopRes.passed`, defaulting to `[]`. -/
@[expose] def checkResYs : CheckLoopRes → List Bool
  | .passed ys => ys
  | _ => []

/-- `andOutOpenedBit` is polynomial-time. -/
@[fun_prop] theorem computable_andOutOpenedBit :
    ComputableInPolyTime andOutOpenedBit encOptAndOut (encSilentOption encBool) := by
  have h1 : ComputableInPolyTime (fun o : HComAndOutput => andOutOpenedBit (some o))
      encHComAndOutput (encSilentOption encBool) :=
    ((encHComAndOutput_elim_polyTime (encP := encUnit) (encE := encSilentOption encBool)
      (g0 := fun _ => none) (g1 := fun p => some p.2.2)
      (g2 := fun _ => none) (g3 := fun _ => none)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
      ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun o => by cases o <;> rfl
  have h2 : ComputableInPolyTime (fun o : Option HComAndOutput =>
      if o.isSome then andOutOpenedBit (some (o.getD .aborted)) else none)
      encOptAndOut (encSilentOption encBool) := by realize_ppt
  exact h2.of_enc_eq fun o => by cases o <;> rfl

/-- `andOutIsAborted` is polynomial-time. -/
@[fun_prop] theorem computable_andOutIsAborted :
    ComputableInPolyTime andOutIsAborted encOptAndOut encBool := by
  have h : ComputableInPolyTime (fun o : Option HComAndOutput => o == some .aborted)
      encOptAndOut encBool := by realize_ppt
  exact h.of_enc_eq fun o => by rcases o with _ | (_ | _ | _ | _) <;> simp [andOutIsAborted]

/-- `otOutDelivered` is polynomial-time. -/
@[fun_prop] theorem computable_otOutDelivered :
    ComputableInPolyTime otOutDelivered encOptOTOut (encSilentOption encBits) := by
  have hconv : ComputableInPolyTime (fun o : Option (OTOutput (List Bool)) =>
      o.map (otOutputEquiv (List Bool))) encOptOTOut (encSilentOption (encSilentOption encBits)) :=
    ComputableInPolyTime.of_eq fun o => by rcases o with _ | (_ | _) <;> rfl
  have hget : ComputableInPolyTime (fun o : Option (Option (List Bool)) => o.getD none)
      (encSilentOption (encSilentOption encBits)) (encSilentOption encBits) := by realize_ppt
  exact (hget.comp hconv).of_enc_eq fun o => by rcases o with _ | (_ | _) <;> rfl

/-- `otOutIsAborted` is polynomial-time. -/
@[fun_prop] theorem computable_otOutIsAborted :
    ComputableInPolyTime otOutIsAborted encOptOTOut encBool := by
  have h : ComputableInPolyTime (fun o : Option (OTOutput (List Bool)) => o == some .aborted)
      encOptOTOut encBool := by realize_ppt
  exact h.of_enc_eq fun o => by rcases o with _ | (_ | _) <;> simp [otOutIsAborted]

/-- `checkResTag` is polynomial-time. -/
@[fun_prop] theorem computable_checkResTag :
    ComputableInPolyTime checkResTag encCheckLoopRes (encFinEnum (Fin 3)) :=
  ((encCheckLoopRes_elim_polyTime (encP := encUnit) (encE := encFinEnum (Fin 3))
    (g0 := fun _ => 0) (g1 := fun _ => 1) (g2 := fun _ => 2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
    ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun r => by cases r <;> rfl

/-- `checkResYs` is polynomial-time. -/
@[fun_prop] theorem computable_checkResYs :
    ComputableInPolyTime checkResYs encCheckLoopRes encBits :=
  ((encCheckLoopRes_elim_polyTime (encP := encUnit) (encE := encBits)
    (g0 := fun _ => []) (g1 := fun p => p.2) (g2 := fun _ => [])
    (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
    ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun r => by cases r <;> rfl

/-- `OTInput.choose` is polynomial-time into `encOTBitsInput`. -/
@[fun_prop] theorem computable_otInput_choose :
    ComputableInPolyTime (OTInput.choose (M := List Bool)) encBool encOTBitsInput :=
  ComputableInPolyTime.of_finite _

/-! ### Oracle-PPT combinators over `mulPartyIface` -/

/-- Sampling `uniformBits (k a)` lowered over `mulPartyIface` for unary `k`. -/
theorem mulOppt_sample_uniformBits {α : Type} {ea : α ↪ List Bool}
    {lim k : α → ℕ} (hk : ComputableInPolyTime k ea encUnary) :
    IsOraclePPTOn ea encBits fun a =>
      mulLow (lim a) (ProbOracleComp.sample (uniformBits (k a))) :=
  mulPartyIface.isOraclePPTOn_lowerWith_sample
    (hk.sampleList.congr fun a => by rw [BitString.eval_uniformBits, BitString.eval_sampleList])

private theorem mulLow_query (lim : ℕ) (c : HetSubSessionCall 2 2 HComMulSubIn) :
    mulLow lim (ProbOracleComp.query (spec := MulPartySpec) c) =
      mulPartyIface.lowerQuery lim c :=
  ProbOracleComp.simulate_query (mulPartyIface.lowerQuery lim) c

/-- Single `qHComAnd` query lowered over `mulPartyIface`. -/
theorem mulOppt_qHComAnd {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} {party : α → Fin 2} {x : α → HComAndInput}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hparty : ComputableInPolyTime party ea (encFinEnum (Fin 2)))
    (hx : ComputableInPolyTime x ea encHComAndInput) :
    IsOraclePPTOn ea encOptAndOut fun a => mulLow (lim a) (qHComAnd (party a) (x a)) := by
  have hq : ComputableInPolyTime (fun a => (party a, x a)) ea hcomAndPartyPort.query :=
    hparty.prod hx
  exact ((IsOraclePPTOn.query_take (0 : Fin 2) hq.encoding_comp hlim).map
    hcomAndPartyPort.replyDecoder.computableInPolyTime).congr fun a _ _ _ => by
      change ProbOracleComp.runWith _ _ _ =
        ProbOracleComp.runWith _
          (mulLow (lim a) (ProbOracleComp.query (spec := MulPartySpec) ⟨0, party a, x a⟩)) _
      rw [mulLow_query]; rfl

/-- Single `qOT` query lowered over `mulPartyIface`. -/
theorem mulOppt_qOT {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} (party : Fin 2) {sid : α → MulOTSID} {x : α → OTInput (List Bool)}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hsid : ComputableInPolyTime sid ea encMulOTSID)
    (hx : ComputableInPolyTime x ea encOTBitsInput) :
    IsOraclePPTOn ea encOptOTOut fun a => mulLow (lim a) (qOT party (sid a) (x a)) := by
  have hsub : ComputableInPolyTime (fun a => (⟨sid a, x a⟩ : SubSessionInput MulOTSID _))
      ea (encSubSessionInput MulOTSID (OTInput (List Bool)) encMulOTSID encOTBitsInput) := by
    realize_ppt
  have hq : ComputableInPolyTime (fun a => (party, (⟨sid a, x a⟩ : SubSessionInput MulOTSID _)))
      ea mulOTPartyPort.query :=
    (ComputableInPolyTime.const party).prod hsub
  exact ((IsOraclePPTOn.query_take (1 : Fin 2) hq.encoding_comp hlim).map
    mulOTPartyPort.replyDecoder.computableInPolyTime).congr fun a _ _ _ => by
      change ProbOracleComp.runWith _ _ _ =
        ProbOracleComp.runWith _
          (mulLow (lim a) (ProbOracleComp.query (spec := MulPartySpec) ⟨1, party, ⟨sid a, x a⟩⟩)) _
      rw [mulLow_query]; rfl

/-! ### Generic bounded-growth `ℕ`-loop rule and the six `HComMulProtocol` loops -/

private theorem iterate_natLoop_eq {Acc : Type} (lim : ℕ) (init : Acc)
    (step : ℕ → Acc → ProbOracleComp MulPartySpec Acc)
    (loop : ℕ → ProbOracleComp MulPartySpec Acc)
    (h0 : loop 0 = pure init) (hsucc : ∀ t, loop (t + 1) = loop t >>= step t) :
    ∀ k, OracleComp.iterate k
        (fun st : ℕ × Acc => (fun v => (st.1 + 1, v)) <$> mulLow lim (step st.1 st.2)) (0, init) =
      (fun v => (k, v)) <$> mulLow lim (loop k)
  | 0 => by simp only [OracleComp.iterate_zero, h0, mulLow, ProbOracleComp.lowerWith_pure]; rfl
  | k + 1 => by
    rw [OracleComp.iterate_succ, iterate_natLoop_eq lim init step loop h0 hsucc k, hsucc]
    dsimp only [mulLow]; rw [ProbOracleComp.lowerWith_bind]
    exact (bind_map_left (fun v => (k, v)) _ _).trans
      (map_bind (fun v => (k + 1, v))
        (ProbOracleComp.lowerWith mulPartyIface lim (loop k))
        (fun a => ProbOracleComp.lowerWith mulPartyIface lim (step k a))).symm

private theorem mulOppt_natLoop {α Acc : Type} {ea : α ↪ List Bool} {eAcc : Acc ↪ List Bool}
    {lim count : α → ℕ} (init : Acc)
    (step : α → ℕ → Acc → ProbOracleComp MulPartySpec Acc)
    (loop : α → ℕ → ProbOracleComp MulPartySpec Acc)
    (h0 : ∀ a, loop a 0 = pure init)
    (hsucc : ∀ a t, loop a (t + 1) = loop a t >>= step a t)
    (hcount : ComputableInPolyTime count ea encUnary)
    (hstep : IsOraclePPTOn (encProd ea (encProd encUnary eAcc)) eAcc
      fun p => mulLow (lim p.1) (step p.1 p.2.1 p.2.2))
    (g : ℕ)
    (hgrow : ∀ a t acc v, v ∈ OracleComp.support (mulLow (lim a) (step a t acc)) →
      (eAcc v).length ≤ (eAcc acc).length + g) :
    IsOraclePPTOn ea eAcc fun a => mulLow (lim a) (loop a (count a)) := by
  let eSt := encProd encUnary eAcc
  have hinc : ComputableInPolyTime (fun p : (α × (ℕ × Acc)) × Acc => p.1.2.1 + 1)
      (encProd (encProd ea eSt) eAcc) encUnary :=
    ComputableInPolyTime.unary_add' (by realize_ppt) (.const 1)
  have hstep' : IsOraclePPTOn (encProd ea eSt) eSt fun p =>
      (fun v => (p.2.1 + 1, v)) <$> mulLow (lim p.1) (step p.1 p.2.1 p.2.2) :=
    hstep.map_with (by realize_ppt)
  have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth
    (initial := fun _ : α => ((0 : ℕ), init)) (count := count)
    (step := fun a st => (fun v => (st.1 + 1, v)) <$> mulLow (lim a) (step a st.1 st.2))
    hcount (.const (0, init)) hstep' (growth := fun _ => g + 2) (.const (g + 2))
    (fun a ⟨t, acc⟩ next hnext => by
      obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      have hvg := hgrow a t acc v hv
      change (encProd encUnary eAcc (t + 1, v)).length ≤
        (encProd encUnary eAcc (t, acc)).length + (g + 2)
      enc_len [hvg])
  refine (hiter.map (ComputableInPolyTime.snd encUnary eAcc)).congr fun a _ _ _ => ?_
  rw [iterate_natLoop_eq (lim a) init (step a) (loop a) (h0 a) (hsucc a) (count a),
    Functor.map_map]
  simp only [id_map']

private theorem mulOppt_unitLoop {α : Type} {ea : α ↪ List Bool}
    {lim count : α → ℕ}
    (step : α → ℕ → ProbOracleComp MulPartySpec Unit)
    (loop : α → ℕ → ProbOracleComp MulPartySpec Unit)
    (h0 : ∀ a, loop a 0 = pure ())
    (hsucc : ∀ a t, loop a (t + 1) = loop a t >>= fun _ => step a t)
    (hcount : ComputableInPolyTime count ea encUnary)
    (hstep : IsOraclePPTOn (encProd ea encUnary) encUnit fun p => mulLow (lim p.1) (step p.1 p.2)) :
    IsOraclePPTOn ea encUnit fun a => mulLow (lim a) (loop a (count a)) := by
  have hp : ComputableInPolyTime (fun p : α × (ℕ × Unit) => (p.1, p.2.1))
      (encProd ea (encProd encUnary encUnit)) (encProd ea encUnary) := by realize_ppt
  exact mulOppt_natLoop () (fun a t _ => step a t) loop h0 hsucc hcount
    (hstep.preprocess hp) 0 (fun _ _ ⟨⟩ ⟨⟩ _ => Nat.le_refl _)

private def checkLoopStep (body : ℕ → List Bool → ProbOracleComp MulPartySpec CheckLoopRes)
    (t : ℕ) : CheckLoopRes → ProbOracleComp MulPartySpec CheckLoopRes
  | .waiting => pure .waiting
  | .failed => pure .failed
  | .passed ys => body t ys

private theorem mulOppt_checkLoop {α : Type} {ea : α ↪ List Bool}
    {lim count : α → ℕ}
    (body : α → ℕ → List Bool → ProbOracleComp MulPartySpec CheckLoopRes)
    (loop : α → ℕ → ProbOracleComp MulPartySpec CheckLoopRes)
    (h0 : ∀ a, loop a 0 = pure (.passed []))
    (hsucc : ∀ a t, loop a (t + 1) = loop a t >>= checkLoopStep (body a) t)
    (hcount : ComputableInPolyTime count ea encUnary)
    (hbody : IsOraclePPTOn (encProd ea (encProd encUnary encBits)) encCheckLoopRes
      fun p => mulLow (lim p.1) (body p.1 p.2.1 p.2.2))
    (hgrow : ∀ a t ys v, v ∈ OracleComp.support (mulLow (lim a) (body a t ys)) →
      (encCheckLoopRes v).length ≤ (encCheckLoopRes (.passed ys)).length + 2) :
    IsOraclePPTOn ea encCheckLoopRes fun a => mulLow (lim a) (loop a (count a)) := by
  let eP := encProd ea (encProd encUnary encCheckLoopRes)
  have hprep : ComputableInPolyTime (fun p : α × (ℕ × CheckLoopRes) =>
      (p.1, (p.2.1, checkResYs p.2.2))) eP (encProd ea (encProd encUnary encBits)) := by realize_ppt
  have hstep : IsOraclePPTOn eP encCheckLoopRes fun p =>
      mulLow (lim p.1) (checkLoopStep (body p.1) p.2.1 p.2.2) :=
    (mulPartyIface.isOraclePPTOn_lowerWith_cond
      (c := fun p : α × (ℕ × CheckLoopRes) => checkResTag p.2.2 == 1)
      (by realize_ppt) (hbody.preprocess hprep)
      (mulPartyIface.isOraclePPTOn_lowerWith_pure
        ((ComputableInPolyTime.snd _ _).comp (.snd _ _)))).congr
      fun ⟨_, _, prev⟩ _ _ _ => by cases prev <;> rfl
  refine mulOppt_natLoop (.passed []) (fun a => checkLoopStep (body a)) loop h0 hsucc hcount
    hstep 2 fun a t prev v hv => ?_
  cases prev with
  | waiting | failed =>
    simp only [checkLoopStep, mulLow, ProbOracleComp.lowerWith_pure] at hv
    rw [OracleComp.eq_of_mem_supportWith_pure hv]; omega
  | passed ys => exact hgrow a t ys v hv

private theorem length_encCheckLoopRes_passed (ys : List Bool) :
    (encCheckLoopRes (.passed ys)).length = ys.length + 2 := by
  rw [encCheckLoopRes_apply]; enc_len [encCheckLoopRes_toSum]

private theorem length_encCheckLoopRes_waiting : (encCheckLoopRes .waiting).length = 1 := by decide

private theorem length_encCheckLoopRes_failed : (encCheckLoopRes .failed).length = 2 := by decide

/-- `commitListLoop` is uniform strict oracle PPT over `mulPartyIface`. -/
theorem mulOppt_commitListLoop {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} (party : Fin 2) {slotFn : α → ℕ → ℕ} {bs : α → List Bool} {k : α → ℕ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hslot : ComputableInPolyTime (fun p : α × ℕ => slotFn p.1 p.2) (encProd ea encUnary) encNat)
    (hbs : ComputableInPolyTime bs ea encBits)
    (hk : ComputableInPolyTime k ea encUnary) :
    IsOraclePPTOn ea encUnit fun a =>
      mulLow (lim a) (commitListLoop party (slotFn a) (bs a) (k a)) := by
  have hb := ComputableInPolyTime.bitsGetDWithInput (hbs.comp (.fst _ _)) (.snd _ _) false
  have hq : ComputableInPolyTime (fun p : α × ℕ =>
      HComAndInput.commit (slotFn p.1 p.2) ((bs p.1).getD p.2 false))
      (encProd ea encUnary) encHComAndInput := by realize_ppt
  exact mulOppt_unitLoop
    (fun a t => qHComAnd party (.commit (slotFn a t) ((bs a).getD t false)) >>= fun _ => pure ())
    (fun a => commitListLoop party (slotFn a) (bs a)) (fun _ => rfl) (fun _ _ => rfl) hk
    (mulPartyIface.isOraclePPTOn_lowerWith_bind
      (mulOppt_qHComAnd (hlim.comp (.fst _ _)) (.const party) hq)
      (mulPartyIface.isOraclePPTOn_lowerWith_pure
        (ea := encProd (encProd ea encUnary) encOptAndOut) (lim := fun z => lim z.1.1)
        (.const ())))

/-- `pollCommitsLoop` is uniform strict oracle PPT over `mulPartyIface`. -/
theorem mulOppt_pollCommitsLoop {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} (party : Fin 2) {slotFn : α → ℕ → ℕ} {k : α → ℕ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hslot : ComputableInPolyTime (fun p : α × ℕ => slotFn p.1 p.2) (encProd ea encUnary) encNat)
    (hk : ComputableInPolyTime k ea encUnary) :
    IsOraclePPTOn ea encBool fun a =>
      mulLow (lim a) (pollCommitsLoop party (slotFn a) (k a)) := by
  let eP := encProd ea (encProd encUnary encBool)
  let ha : ComputableInPolyTime Prod.fst eP ea := .fst _ _
  let ht : ComputableInPolyTime (fun p : α × (ℕ × Bool) => p.2.1) eP encUnary :=
    (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  have hs := hslot.comp (ha.prod ht)
  have hq : ComputableInPolyTime (fun p : α × (ℕ × Bool) =>
      HComAndInput.queryCommit (slotFn p.1 p.2.1)) eP encHComAndInput := by realize_ppt
  have hpost : ComputableInPolyTime (fun z : (α × (ℕ × Bool)) × Option HComAndOutput =>
      z.2 == some (.committed (slotFn z.1.1 z.1.2.1))) (encProd eP encOptAndOut) encBool := by
    have hs' := hs.comp (ComputableInPolyTime.fst eP encOptAndOut)
    realize_ppt
  exact mulOppt_natLoop true
    (fun a t ok =>
      if !ok then pure false
      else qHComAnd party (.queryCommit (slotFn a t)) >>= fun out =>
        pure (out == some (.committed (slotFn a t))))
    (fun a => pollCommitsLoop party (slotFn a))
    (fun _ => rfl) (fun _ _ => rfl) hk
    (mulPartyIface.isOraclePPTOn_lowerWith_cond (by realize_ppt)
      (mulPartyIface.isOraclePPTOn_lowerWith_pure (.const false))
      (mulPartyIface.isOraclePPTOn_lowerWith_bind
        (mulOppt_qHComAnd (hlim.comp ha) (.const party) hq)
        (mulPartyIface.isOraclePPTOn_lowerWith_pure hpost)))
    0 (fun _ _ acc v _ => by cases acc <;> cases v <;> decide)

/-- `openCheckPairLoop` is uniform strict oracle PPT over `mulPartyIface`. -/
theorem mulOppt_openCheckPairLoop {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} {linY linA : α → ℕ → Bool → List ℕ} {es : α → List Bool} {k : α → ℕ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hY : ComputableInPolyTime (fun p : (α × ℕ) × Bool => linY p.1.1 p.1.2 p.2)
      (encProd (encProd ea encUnary) encBool) encSlotList)
    (hA : ComputableInPolyTime (fun p : (α × ℕ) × Bool => linA p.1.1 p.1.2 p.2)
      (encProd (encProd ea encUnary) encBool) encSlotList)
    (hes : ComputableInPolyTime es ea encBits)
    (hk : ComputableInPolyTime k ea encUnary) :
    IsOraclePPTOn ea encUnit fun a =>
      mulLow (lim a) (openCheckPairLoop (linY a) (linA a) (es a) (k a)) := by
  have he := ComputableInPolyTime.bitsGetDWithInput (hes.comp (.fst _ _)) (.snd _ _) false
  have hy := hY.comp (ComputableInPolyTime.id'.prod he)
  have hA' := hA.comp (ComputableInPolyTime.id'.prod he)
  have hqY : ComputableInPolyTime (fun p : α × ℕ =>
      HComAndInput.openLin (linY p.1 p.2 ((es p.1).getD p.2 false)))
      (encProd ea encUnary) encHComAndInput := by realize_ppt
  have hqA : ComputableInPolyTime (fun p : α × ℕ =>
      HComAndInput.openLin (linA p.1 p.2 ((es p.1).getD p.2 false)))
      (encProd ea encUnary) encHComAndInput := by realize_ppt
  exact mulOppt_unitLoop
    (fun a t => do
      let e := (es a).getD t false
      let _ ← qHComAnd 0 (.openLin (linY a t e))
      let _ ← qHComAnd 0 (.openLin (linA a t e))
      pure ())
    (fun a => openCheckPairLoop (linY a) (linA a) (es a)) (fun _ => rfl) (fun _ _ => rfl) hk
    (mulPartyIface.isOraclePPTOn_lowerWith_bind
      (mulOppt_qHComAnd (hlim.comp (.fst _ _)) (.const 0) hqY)
      (mulPartyIface.isOraclePPTOn_lowerWith_bind
        (mulOppt_qHComAnd ((hlim.comp (.fst _ _)).comp (.fst _ _)) (.const 0)
          (hqA.comp (.fst _ _)))
        (mulPartyIface.isOraclePPTOn_lowerWith_pure
          (ea := encProd (encProd (encProd ea encUnary) encOptAndOut) encOptAndOut)
          (lim := fun z => lim z.1.1.1) (.const ()))))

private def checkRecvCombine (ys : List Bool) (e vt v0 ch : Bool)
    (oy oa : Option HComAndOutput) : CheckLoopRes :=
  if (andOutOpenedBit oy).isSome && (andOutOpenedBit oa).isSome then
    let y := (andOutOpenedBit oy).getD false
    let a := (andOutOpenedBit oa).getD false
    if a == ((vt ^^ (e && v0)) ^^ (y && ch)) then .passed (ys ++ [y]) else .failed
  else if andOutIsAborted oy || andOutIsAborted oa then .failed
  else .waiting

private theorem length_checkRecvCombine_le (ys : List Bool) (e vt v0 ch : Bool)
    (oy oa : Option HComAndOutput) :
    (encCheckLoopRes (checkRecvCombine ys e vt v0 ch oy oa)).length ≤
      (encCheckLoopRes (.passed ys)).length + 2 := by
  dsimp only [checkRecvCombine]
  split_ifs <;>
    simp only [length_encCheckLoopRes_passed, length_encCheckLoopRes_failed,
      length_encCheckLoopRes_waiting, List.length_append, List.length_singleton] <;>
    omega

private theorem computable_checkRecvCombine_with {β : Type} {eb : β ↪ List Bool}
    {ys : β → List Bool} {e vt v0 ch : β → Bool} {oy oa : β → Option HComAndOutput}
    (hys : ComputableInPolyTime ys eb encBits) (he : ComputableInPolyTime e eb encBool)
    (hvt : ComputableInPolyTime vt eb encBool) (hv0 : ComputableInPolyTime v0 eb encBool)
    (hch : ComputableInPolyTime ch eb encBool)
    (hoy : ComputableInPolyTime oy eb encOptAndOut)
    (hoa : ComputableInPolyTime oa eb encOptAndOut) :
    ComputableInPolyTime (fun b =>
      checkRecvCombine (ys b) (e b) (vt b) (v0 b) (ch b) (oy b) (oa b)) eb encCheckLoopRes := by
  have hyb : ComputableInPolyTime (fun b => (andOutOpenedBit (oy b)).getD false) eb encBool := by
    realize_ppt
  have happ := ComputableInPolyTime.bitsAppend hys
    ((ComputableInPolyTime.of_finite (fun x : Bool => [x])).comp hyb)
  realize_ppt [checkRecvCombine]

private def checkRecvBody (linY linA : ℕ → Bool → List ℕ) (vShift : ℕ)
    (es vs : List Bool) (ch : Bool) (t : ℕ) (ys : List Bool) :
    ProbOracleComp MulPartySpec CheckLoopRes := do
  let e := es.getD t false
  let oy ← qHComAnd 1 (.queryOpen (linY t e))
  let oa ← qHComAnd 1 (.queryOpen (linA t e))
  pure (checkRecvCombine ys e (vs.getD (vShift + t + 1) false) (vs.getD 0 false) ch oy oa)

private theorem checkRecvLoop_succ (linY linA : ℕ → Bool → List ℕ) (vShift : ℕ)
    (es vs : List Bool) (ch : Bool) (t : ℕ) :
    checkRecvLoop linY linA vShift es vs ch (t + 1) =
      checkRecvLoop linY linA vShift es vs ch t >>=
        checkLoopStep (checkRecvBody linY linA vShift es vs ch) t := by
  refine congrArg (_ >>= ·) (funext fun prev => ?_)
  cases prev with
  | waiting | failed => rfl
  | passed ys =>
    refine congrArg (_ >>= ·) (funext fun oy => congrArg (_ >>= ·) (funext fun oa => ?_))
    rcases oy with _ | (_ | _ | _ | _) <;> rcases oa with _ | (_ | _ | _ | _) <;>
      try rfl
    simp only [checkRecvCombine, andOutOpenedBit, Option.isSome_some, Option.getD_some,
      Bool.and_self, ↓reduceIte]
    split_ifs with h <;> simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- `checkRecvLoop` is uniform strict oracle PPT over `mulPartyIface`. -/
theorem mulOppt_checkRecvLoop {α : Type} {ea : α ↪ List Bool}
    {lim vShift k : α → ℕ} {linY linA : α → ℕ → Bool → List ℕ}
    {es vs : α → List Bool} {ch : α → Bool}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hY : ComputableInPolyTime (fun p : (α × ℕ) × Bool => linY p.1.1 p.1.2 p.2)
      (encProd (encProd ea encUnary) encBool) encSlotList)
    (hA : ComputableInPolyTime (fun p : (α × ℕ) × Bool => linA p.1.1 p.1.2 p.2)
      (encProd (encProd ea encUnary) encBool) encSlotList)
    (hsh : ComputableInPolyTime vShift ea encUnary)
    (hes : ComputableInPolyTime es ea encBits) (hvs : ComputableInPolyTime vs ea encBits)
    (hch : ComputableInPolyTime ch ea encBool) (hk : ComputableInPolyTime k ea encUnary) :
    IsOraclePPTOn ea encCheckLoopRes fun a =>
      mulLow (lim a) (checkRecvLoop (linY a) (linA a) (vShift a) (es a) (vs a) (ch a) (k a)) := by
  let eP := encProd ea (encProd encUnary encBits)
  let ha : ComputableInPolyTime Prod.fst eP ea := .fst _ _
  let ht : ComputableInPolyTime (fun p : α × (ℕ × List Bool) => p.2.1) eP encUnary :=
    (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  let hys : ComputableInPolyTime (fun p : α × (ℕ × List Bool) => p.2.2) eP encBits :=
    (ComputableInPolyTime.snd _ _).comp (.snd _ _)
  have he := ComputableInPolyTime.bitsGetDWithInput (hes.comp ha) ht false
  have hvt := ComputableInPolyTime.bitsGetDWithInput (hvs.comp ha)
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' (hsh.comp ha) ht) (.const 1))
    false
  have hv0 := ComputableInPolyTime.bitsGetDWithInput (hvs.comp ha) (.const 0) false
  have hqY : ComputableInPolyTime (fun p : α × (ℕ × List Bool) =>
      HComAndInput.queryOpen (linY p.1 p.2.1 ((es p.1).getD p.2.1 false))) eP encHComAndInput := by
    have := hY.comp ((ha.prod ht).prod he); realize_ppt
  have hqA : ComputableInPolyTime (fun p : α × (ℕ × List Bool) =>
      HComAndInput.queryOpen (linA p.1 p.2.1 ((es p.1).getD p.2.1 false))) eP encHComAndInput := by
    have := hA.comp ((ha.prod ht).prod he); realize_ppt
  let f1 := ComputableInPolyTime.fst eP encOptAndOut
  let f2 := ComputableInPolyTime.fst (encProd eP encOptAndOut) encOptAndOut
  let fp := f1.comp f2
  have hcomb := computable_checkRecvCombine_with (hys.comp fp) (he.comp fp) (hvt.comp fp)
    (hv0.comp fp) ((hch.comp ha).comp fp) ((ComputableInPolyTime.snd eP encOptAndOut).comp f2)
    (ComputableInPolyTime.snd _ _)
  refine mulOppt_checkLoop
    (fun a => checkRecvBody (linY a) (linA a) (vShift a) (es a) (vs a) (ch a))
    (fun a => checkRecvLoop (linY a) (linA a) (vShift a) (es a) (vs a) (ch a))
    (fun _ => rfl) (fun a => checkRecvLoop_succ _ _ _ _ _ _) hk
    (mulPartyIface.isOraclePPTOn_lowerWith_bind
      (mulOppt_qHComAnd (hlim.comp ha) (.const 1) hqY)
      (mulPartyIface.isOraclePPTOn_lowerWith_bind
        (mulOppt_qHComAnd ((hlim.comp ha).comp f1) (.const 1) (hqA.comp f1))
        (mulPartyIface.isOraclePPTOn_lowerWith_pure hcomb)))
    fun a t ys v hv => ?_
  dsimp only [checkRecvBody] at hv
  supp_cases hv [mulLow, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
    OracleComp.support, FunctionOracleComp, ProbOracleComp, mulPartyIface, hetMultiPartyInterface]
  exact length_checkRecvCombine_le ys _ _ _ (ch a) _ _

/-- `openB2Loop` is uniform strict oracle PPT over `mulPartyIface`. -/
theorem mulOppt_openB2Loop {α : Type} {ea : α ↪ List Bool}
    {lim c κ mId j k : α → ℕ} {es ys : α → List Bool}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hj : ComputableInPolyTime j ea encNat)
    (hes : ComputableInPolyTime es ea encBits) (hys : ComputableInPolyTime ys ea encBits)
    (hk : ComputableInPolyTime k ea encUnary) :
    IsOraclePPTOn ea encUnit fun a =>
      mulLow (lim a) (openB2Loop (c a) (κ a) (mId a) (j a) (es a) (ys a) (k a)) := by
  let ha : ComputableInPolyTime Prod.fst (encProd ea encUnary) ea := .fst _ _
  let ht : ComputableInPolyTime Prod.snd (encProd ea encUnary) encUnary := .snd _ _
  have he := ComputableInPolyTime.bitsGetDWithInput (hes.comp ha) ht false
  have hy := ComputableInPolyTime.bitsGetDWithInput (hys.comp ha) ht false
  have hlin := computable_linB2 (hc.comp ha) (hκ.comp ha) (hm.comp ha) (hj.comp ha)
    (ComputableInPolyTime.unary_to_binary.comp ht) he hy
  have hq : ComputableInPolyTime (fun p : α × ℕ =>
      HComAndInput.openLin (linB2 (c p.1) (κ p.1) (mId p.1) (j p.1) p.2
        ((es p.1).getD p.2 false) ((ys p.1).getD p.2 false)))
      (encProd ea encUnary) encHComAndInput := by realize_ppt
  exact mulOppt_unitLoop
    (fun a t => qHComAnd 1 (.openLin (linB2 (c a) (κ a) (mId a) (j a) t
      ((es a).getD t false) ((ys a).getD t false))) >>= fun _ => pure ())
    (fun a => openB2Loop (c a) (κ a) (mId a) (j a) (es a) (ys a)) (fun _ => rfl) (fun _ _ => rfl) hk
    (mulPartyIface.isOraclePPTOn_lowerWith_bind
      (mulOppt_qHComAnd (hlim.comp ha) (.const 1) hq)
      (mulPartyIface.isOraclePPTOn_lowerWith_pure
        (ea := encProd (encProd ea encUnary) encOptAndOut) (lim := fun z => lim z.1.1)
        (.const ())))

private def verifyB2Combine (a : Bool) (ob : Option HComAndOutput) : CheckLoopRes :=
  if (andOutOpenedBit ob).isSome then
    if (andOutOpenedBit ob).getD false == a then .passed [] else .failed
  else if andOutIsAborted ob then .failed
  else .waiting

private theorem computable_verifyB2Combine :
    ComputableInPolyTime (fun q : Bool × Option HComAndOutput => verifyB2Combine q.1 q.2)
      (encProd encBool encOptAndOut) encCheckLoopRes := by
  dsimp only [verifyB2Combine]; realize_ppt

private def verifyB2Body (c κ mId j : ℕ) (R : Bool) (rMasks uMasks es : List Bool)
    (t : ℕ) (_ : List Bool) : ProbOracleComp MulPartySpec CheckLoopRes := do
  let K := mulCheckReps κ
  let e := es.getD t false
  let y := rMasks.getD (K + t) false ^^ (e && R)
  let a := uMasks.getD (K + t + 1) false ^^ (e && uMasks.getD 0 false)
  let ob ← qHComAnd 0 (.queryOpen (linB2 c κ mId j t e y))
  pure (verifyB2Combine a ob)

private theorem verifyB2Loop_succ (c κ mId j : ℕ) (R : Bool) (rMasks uMasks es : List Bool)
    (t : ℕ) :
    verifyB2Loop c κ mId j R rMasks uMasks es (t + 1) =
      verifyB2Loop c κ mId j R rMasks uMasks es t >>=
        checkLoopStep (verifyB2Body c κ mId j R rMasks uMasks es) t := by
  refine congrArg (_ >>= ·) (funext fun prev => ?_)
  cases prev with
  | waiting | failed => rfl
  | passed _ =>
    refine congrArg (_ >>= ·) (funext fun ob => ?_)
    rcases ob with _ | (_ | ⟨_, b⟩ | _ | _) <;> try rfl
    simp only [verifyB2Combine, andOutOpenedBit, Option.isSome_some, Option.getD_some,
      List.getD_eq_getElem?_getD, beq_iff_eq, ↓reduceIte]
    split_ifs <;> rfl

/-- `verifyB2Loop` is uniform strict oracle PPT over `mulPartyIface`. -/
theorem mulOppt_verifyB2Loop {α : Type} {ea : α ↪ List Bool}
    {lim c κ mId j k : α → ℕ} {R : α → Bool} {rMasks uMasks es : α → List Bool}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hc : ComputableInPolyTime c ea encNat) (hκ : ComputableInPolyTime κ ea encUnary)
    (hm : ComputableInPolyTime mId ea encNat) (hj : ComputableInPolyTime j ea encNat)
    (hR : ComputableInPolyTime R ea encBool)
    (hrM : ComputableInPolyTime rMasks ea encBits) (huM : ComputableInPolyTime uMasks ea encBits)
    (hes : ComputableInPolyTime es ea encBits) (hk : ComputableInPolyTime k ea encUnary) :
    IsOraclePPTOn ea encCheckLoopRes fun a =>
      mulLow (lim a)
        (verifyB2Loop (c a) (κ a) (mId a) (j a) (R a) (rMasks a) (uMasks a) (es a) (k a)) := by
  have hKt : ComputableInPolyTime (fun p : α × (ℕ × List Bool) => mulCheckReps (κ p.1) + p.2.1)
      (encProd ea (encProd encUnary encBits)) encUnary :=
    ComputableInPolyTime.unary_add'
      (computable_mulCheckReps_unary (by realize_ppt)) (by realize_ppt)
  have he := ComputableInPolyTime.bitsGetDWithInput (encIn := encProd ea (encProd encUnary encBits))
    (by realize_ppt : ComputableInPolyTime (fun p : α × (ℕ × List Bool) => es p.1) _ encBits)
    (by realize_ppt : ComputableInPolyTime (fun p : α × (ℕ × List Bool) => p.2.1) _ encUnary) false
  have hrt := ComputableInPolyTime.bitsGetDWithInput
    (encIn := encProd ea (encProd encUnary encBits))
    (by realize_ppt : ComputableInPolyTime (fun p : α × (ℕ × List Bool) => rMasks p.1) _ encBits)
    hKt false
  have hut := ComputableInPolyTime.bitsGetDWithInput
    (encIn := encProd ea (encProd encUnary encBits))
    (by realize_ppt : ComputableInPolyTime (fun p : α × (ℕ × List Bool) => uMasks p.1) _ encBits)
    (ComputableInPolyTime.unary_add' hKt (.const 1)) false
  have hu0 := ComputableInPolyTime.bitsGetDWithInput
    (encIn := encProd ea (encProd encUnary encBits))
    (by realize_ppt : ComputableInPolyTime (fun p : α × (ℕ × List Bool) => uMasks p.1) _ encBits)
    (.const 0) false
  have hy : ComputableInPolyTime (fun p : α × (ℕ × List Bool) =>
      (rMasks p.1).getD (mulCheckReps (κ p.1) + p.2.1) false ^^
        ((es p.1).getD p.2.1 false && R p.1))
      (encProd ea (encProd encUnary encBits)) encBool := by realize_ppt
  have hA : ComputableInPolyTime (fun p : α × (ℕ × List Bool) =>
      (uMasks p.1).getD (mulCheckReps (κ p.1) + p.2.1 + 1) false ^^
        ((es p.1).getD p.2.1 false && (uMasks p.1).getD 0 false))
      (encProd ea (encProd encUnary encBits)) encBool := by realize_ppt
  have hlin := computable_linB2 (c := fun p : α × (ℕ × List Bool) => c p.1)
    (κ := fun p => κ p.1) (mId := fun p => mId p.1) (j := fun p => j p.1) (t := fun p => p.2.1)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) he hy
  have hq : ComputableInPolyTime (fun p : α × (ℕ × List Bool) =>
      HComAndInput.queryOpen (linB2 (c p.1) (κ p.1) (mId p.1) (j p.1) p.2.1
        ((es p.1).getD p.2.1 false)
        ((rMasks p.1).getD (mulCheckReps (κ p.1) + p.2.1) false ^^
          ((es p.1).getD p.2.1 false && R p.1))))
      (encProd ea (encProd encUnary encBits)) encHComAndInput := by realize_ppt
  have hpost := computable_verifyB2Combine.comp
    ((hA.comp (ComputableInPolyTime.fst (encProd ea (encProd encUnary encBits)) encOptAndOut)).prod
      (ComputableInPolyTime.snd _ _))
  refine mulOppt_checkLoop
    (fun a => verifyB2Body (c a) (κ a) (mId a) (j a) (R a) (rMasks a) (uMasks a) (es a))
    (fun a => verifyB2Loop (c a) (κ a) (mId a) (j a) (R a) (rMasks a) (uMasks a) (es a))
    (fun _ => rfl) (fun a => verifyB2Loop_succ _ _ _ _ _ _ _ _) hk
    (mulPartyIface.isOraclePPTOn_lowerWith_bind
      (mulOppt_qHComAnd (lim := fun p => lim p.1) (by realize_ppt) (.const 0) hq)
      (mulPartyIface.isOraclePPTOn_lowerWith_pure hpost))
    fun a t ys v hv => ?_
  dsimp only [verifyB2Body] at hv
  supp_cases hv [mulLow, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
    OracleComp.support, FunctionOracleComp, ProbOracleComp, mulPartyIface, hetMultiPartyInterface]
  dsimp only [verifyB2Combine]
  split_ifs <;> simp only [length_encCheckLoopRes_passed, length_encCheckLoopRes_failed,
    length_encCheckLoopRes_waiting, List.length_nil] <;> omega

end Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal

end
