/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimCore
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.LinAlg
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer.Ports

/-!
# Computable Word-State Straight-Line Simulator for String OT

Defines the association-list, word-encodable state `StringOTSimWordState`, its total binary framing
codec (`encStringOTSimWordState`, `stringOTSimWordStateDecoder`), its abstraction
`StringOTSimWordState.toSimState` into `StringOTSimState N`, and the computable straight-line
simulator `stringOTSimWord len` mirroring `stringOTSim len`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/StringOT/SimCore.lean`).

Every `noncomputable` primitive in `stringOTSim` is replaced by a computable counterpart:

* `Classical.propDecidable (IsSurjOn ...)` is replaced by `isSurjWord` (`SimWord.LinAlg`).
* `ProbComp.sampleFinset` on affine cosets and linear fibers is replaced by `completeAff` and
  `completeFib` mapped over a single `BitString.uniformBits N` draw.
* `ProbComp.uniform Bool` is replaced by `unifBool` (`Functionality.CoinTossing`).
* `recvFromSent : Bool` records when the receiver's ciphertext aliases `sentCipher` after
  `deliverCipher`, avoiding copying an arbitrarily large off-trace `sentCipher` into `recvCipher`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.StringOTSimWordState`, `encStringOTSimWordState`,
  `stringOTSimWordStateDecoder`: finite association-list state and total binary codec.
* `Cslib.Crypto.Protocols.UC.StringOTSimWordState.toSimState`: abstraction map into
  `StringOTSimState N`.
* `Cslib.Crypto.Protocols.UC.stringOTSimWord`: computable universal straight-line simulator for
  `stringOTProtocol len` over `(fotFixedLen len).toProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.stringOTSimWord_polyBounded`: `(stringOTSimWord len).PolyBounded 8`,
  uniformly in `len`, `κ`, and `C`.

## Scope and guarantees

All definitions live in this library's two-party, static-corruption, pull-based UC model; no
equivalence with interactive Turing machine UC is claimed.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open Turing.MultiTapeTM
open Cslib.BitString
open Cslib.Crypto.Protocols.UC.StringOT
open Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal

/-! ### Word-encodable simulator state and total codec -/

/-- Association-list, word-encodable internal state of `stringOTSimWord len`. -/
structure StringOTSimWordState : Type where
  /-- Simulated per-session state of dynamic `fot Bool` instances, keyed by session ID. -/
  sub : List (ℕ × OTState Bool) := []
  /-- Wire ciphertext emitted by the honest sender, if `readCipher` has fired. -/
  sentCipher : Option StringOTCipher := none
  /-- Wire ciphertext stored for the honest receiver when `recvFromSent = false`. -/
  recvCipher : Option StringOTCipher := none
  /-- When `true`, the receiver's ciphertext aliases `sentCipher` instead of copying it on
  `deliverCipher`. -/
  recvFromSent : Bool := false
  /-- Whether the outer receiver-abort backdoor has fired. -/
  outerAborted : Bool := false
  /-- Whether the simulator has already triggered ideal `fotFixedLen` delivery. -/
  idealDelivered : Bool := false
  /-- Whether the simulator has already triggered ideal `fotFixedLen` abort. -/
  idealAborted : Bool := false
  /-- Revealed branch-`0` coordinate-value pairs `(idx, bit)`. -/
  rev0 : List (ℕ × Bool) := []
  /-- Revealed branch-`1` coordinate-value pairs `(idx, bit)`. -/
  rev1 : List (ℕ × Bool) := []
  /-- Extracted branch bit and sampled full preimage (`List Bool` of length `N`). -/
  extracted : Option (Bool × List Bool) := none
  deriving DecidableEq, Repr

/-- Framed binary encoding and total decoder for `StringOTSimWordState`. -/
dec_structure encStringOTSimWordState stringOTSimWordStateDecoder : StringOTSimWordState where
  sub : (Decoder.list (Decoder.nat.pair otBoolStateDecoder)),
  sentCipher : (Decoder.option stringOTCipherDecoder),
  recvCipher : (Decoder.option stringOTCipherDecoder),
  recvFromSent : Decoder.bool,
  outerAborted : Decoder.bool,
  idealDelivered : Decoder.bool,
  idealAborted : Decoder.bool,
  rev0 : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  rev1 : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  extracted : (Decoder.option (Decoder.bool.pair Decoder.bits))

/-- Look up the simulated `fot Bool` state of session `sid`, defaulting to `{}`. -/
@[expose] def StringOTSimWordState.subAt (s : StringOTSimWordState) (sid : ℕ) : OTState Bool :=
  (s.sub.lookup sid).getD {}

/-- Effective ciphertext delivered to the honest receiver, resolving the `recvFromSent` alias. -/
@[expose] def StringOTSimWordState.effectiveRecvCipher (s : StringOTSimWordState) :
    Option StringOTCipher :=
  if s.recvFromSent then s.sentCipher else s.recvCipher

/-- Revealed coordinate-value list for branch `b` (`false ↦ rev0`, `true ↦ rev1`). -/
@[expose] def StringOTSimWordState.revList (s : StringOTSimWordState) (b : Bool) :
    List (ℕ × Bool) :=
  if b then s.rev1 else s.rev0

/-- Prepend revealed coordinate `sid` with bit `bit` on branch `b`. -/
@[expose] def StringOTSimWordState.recordRev (s : StringOTSimWordState) (b : Bool) (sid : ℕ)
    (bit : Bool) : StringOTSimWordState :=
  if b then { s with rev1 := (sid, bit) :: s.rev1 }
  else { s with rev0 := (sid, bit) :: s.rev0 }

/-- Write `sentCipher := some c` while preserving `effectiveRecvCipher` even on off-trace states
where `sentCipher = none` and `recvFromSent = true`. -/
@[expose] def StringOTSimWordState.setSentCipher (s : StringOTSimWordState) (c : StringOTCipher) :
    StringOTSimWordState :=
  { s with
    sentCipher := some c
    recvFromSent := false
    recvCipher := if s.recvFromSent then none else s.recvCipher }

/-- Whether all `N` dynamic `fot Bool` sessions `0, …, N - 1` have been delivered. -/
@[expose] def StringOTSimWordState.allDelivered (N : ℕ) (s : StringOTSimWordState) : Bool :=
  (List.range N).all fun i => (s.subAt i).delivered

/-- Extract the corrupted sender's effective string pair `(m₀, m₁)` from wire ciphertext `c` and
recorded bit-OT inputs in `s.sub`. -/
@[expose] def StringOTSimWordState.extractMsgs (N l M : ℕ) (s : StringOTSimWordState)
    (c : StringOTCipher) : OTMessages (List Bool) :=
  let r0 := (List.range N).map fun i => ((s.subAt i).senderMsgs.map (·.m₀)).getD false
  let r1 := (List.range N).map fun i => ((s.subAt i).senderMsgs.map (·.m₁)).getD false
  ⟨maskMsg false l M c.ct0 c.seed0 r0, maskMsg true l M c.ct1 c.seed1 r1⟩

/-- Interpret a word state `s : StringOTSimWordState` as `StringOTSimState N`. -/
@[expose] def StringOTSimWordState.toSimState (N : ℕ) (s : StringOTSimWordState) :
    StringOTSimState N where
  sub := s.subAt
  sentCipher := s.sentCipher
  recvCipher := s.effectiveRecvCipher
  outerAborted := s.outerAborted
  idealDelivered := s.idealDelivered
  idealAborted := s.idealAborted
  rev0 := revSet N s.rev0
  rev1 := revSet N s.rev1
  val0 := revVal N s.rev0
  val1 := revVal N s.rev1
  extracted := s.extracted.map fun p => (p.1, BitString.ofList N p.2)

/-! ### Computable simulator handlers -/

namespace StringOTSimWord.Internal

/-- Computable single-draw sampler of an `N`-bit word uniform over the affine coset defined by
`rev`. -/
@[expose] def sampleAffWord (N : ℕ) (rev : List (ℕ × Bool)) : ProbComp (List Bool) :=
  completeAff N rev <$> uniformBits N

/-- Computable post-seed branch of `simReadCipherWord` for a corrupted receiver (`C = {1}`). -/
@[expose] def simReadCipherCorruptRecvWord (len : ℕ → ℕ) (κ : ℕ) (seed0 seed1 : List Bool)
    (s : StringOTSimWordState) :
    ProbOracleComp IdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR × StringOTSimWordState) :=
  let l := len κ
  let M := stringOTHashInput len κ
  let N := stringOTCount len κ
  let ok0 := isSurjWord false l M seed0 s.rev0
  let ok1 := isSurjWord true l M seed1 s.rev1
  if ok0 && ok1 then do
    let ct0 ← ProbOracleComp.sample (uniformBits l)
    let ct1 ← ProbOracleComp.sample (uniformBits l)
    let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
    return (.inr (.inl (.cipher (some c))), { s.setSentCipher c with extracted := none })
  else if !ok0 && ok1 then do
    let m0 ← extractIdealMsg false
    let r0 ← ProbOracleComp.sample (sampleAffWord N s.rev0)
    let ct1 ← ProbOracleComp.sample (uniformBits l)
    let c : StringOTCipher := { seed0, seed1, ct0 := maskMsg false l M m0 seed0 r0, ct1 }
    return (.inr (.inl (.cipher (some c))),
      { s.setSentCipher c with extracted := some (false, r0) })
  else if ok0 && !ok1 then do
    let m1 ← extractIdealMsg true
    let r1 ← ProbOracleComp.sample (sampleAffWord N s.rev1)
    let ct0 ← ProbOracleComp.sample (uniformBits l)
    let c : StringOTCipher := { seed0, seed1, ct0, ct1 := maskMsg true l M m1 seed1 r1 }
    return (.inr (.inl (.cipher (some c))), { s.setSentCipher c with extracted := some (true, r1) })
  else do
    let ct0 ← ProbOracleComp.sample (uniformBits l)
    let ct1 ← ProbOracleComp.sample (uniformBits l)
    let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
    return (.inr (.inl (.cipher (some c))), s.setSentCipher c)

/-- Computable `readCipher` handler for `stringOTSimWord` (`≤ 8` calls). -/
@[expose] def simReadCipherWord (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : StringOTSimWordState) :
    ProbOracleComp IdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR × StringOTSimWordState) :=
  let l := len κ
  let M := stringOTHashInput len κ
  if (0 : Fin 2) ∈ C || s.sentCipher.isSome then pure (.inr (.inl (.cipher none)), s)
  else do
    let st ← queryIdealStatus
    if !st.senderReady then return (.inr (.inl (.cipher none)), s)
    else do
      let seed0 ← ProbOracleComp.sample (uniformBits (l * M))
      let seed1 ← ProbOracleComp.sample (uniformBits (l * M))
      if (1 : Fin 2) ∉ C then do
        let ct0 ← ProbOracleComp.sample (uniformBits l)
        let ct1 ← ProbOracleComp.sample (uniformBits l)
        let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
        return (.inr (.inl (.cipher (some c))), s.setSentCipher c)
      else
        simReadCipherCorruptRecvWord len κ seed0 seed1 s

/-- Computable `deliverCipher` handler for `stringOTSimWord` (`≤ 1` call). -/
@[expose] def simDeliverCipherWord (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : StringOTSimWordState) :
    ProbOracleComp IdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR × StringOTSimWordState) :=
  let N := stringOTCount len κ
  if (0 : Fin 2) ∉ C && (1 : Fin 2) ∉ C && !s.outerAborted && s.effectiveRecvCipher.isNone then
    if s.sentCipher.isSome then
      let s1 := { s with recvFromSent := true }
      if s1.allDelivered N && !s1.idealDelivered && !s1.idealAborted then do
        let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
        return (.inr (.inl .ack), { s1 with idealDelivered := true })
      else pure (.inr (.inl .ack), s1)
    else pure (.inr (.inl .ack), s)
  else pure (.inr (.inl .ack), s)

/-- Record revealed branch bit `bit` at coordinate `sid` on branch `b` and mark sub-session
`sid` delivered with `(bit, bit)`. -/
@[expose] def simDeliverSubCorruptRecvSetBit (b : Bool) (sid : ℕ) (bit : Bool)
    (st0 : StringOTSimWordState) : StringOTSimWordState :=
  let st1 := st0.recordRev b sid bit
  let prev' : OTState Bool :=
    { st1.subAt sid with senderMsgs := some ⟨bit, bit⟩, delivered := true }
  { st1 with sub := (sid, prev') :: st1.sub }

/-- Computable no-extraction sub-branch (`sentCipher = some c`, `extracted = none`) of
`simDeliverSubCorruptRecvWord`. -/
@[expose] def simDeliverSubCorruptRecvNoneExtWord (len : ℕ → ℕ) (κ sid : ℕ) (b : Bool)
    (c : StringOTCipher) (s : StringOTSimWordState) :
    ProbOracleComp IdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR × StringOTSimWordState) :=
  let l := len κ
  let M := stringOTHashInput len κ
  let N := stringOTCount len κ
  if isSurjWord b l M (c.seed b) ((sid, false) :: s.revList b) then do
    let bit ← ProbOracleComp.sample unifBool
    return (.inr (.inr (.inr .ack)), simDeliverSubCorruptRecvSetBit b sid bit s)
  else do
    let mb ← extractIdealMsg b
    let rrefSt := rref (branchEqs b l M (c.seed b) (c.ct b) mb (s.revList b))
    if rrefSt.consistent then do
      let rb ← ProbOracleComp.sample (completeFib N (s.revList b) rrefSt.pivots <$>
        uniformBits N)
      let s' := simDeliverSubCorruptRecvSetBit b sid (rb.getD sid false) s
      return (.inr (.inr (.inr .ack)), { s' with extracted := some (b, rb) })
    else
      return (.inr (.inr (.inr .ack)), s)

/-- Computable `receiverChoice = some b` branch of `simDeliverSubCorruptRecvWord`. -/
@[expose] def simDeliverSubCorruptRecvSomeWord (len : ℕ → ℕ) (κ sid : ℕ) (b : Bool)
    (s : StringOTSimWordState) :
    ProbOracleComp IdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR × StringOTSimWordState) := do
  let st ← queryIdealStatus
  if !st.senderReady then return (.inr (.inr (.inr .ack)), s)
  else
    s.sentCipher.elim
      (do
        let bit ← ProbOracleComp.sample unifBool
        return (.inr (.inr (.inr .ack)), simDeliverSubCorruptRecvSetBit b sid bit s))
      fun c => s.extracted.elim
        (simDeliverSubCorruptRecvNoneExtWord len κ sid b c s)
        fun ext =>
          if b = ext.1 then
            return (.inr (.inr (.inr .ack)),
              simDeliverSubCorruptRecvSetBit b sid (ext.2.getD sid false) s)
          else do
            let bit ← ProbOracleComp.sample unifBool
            return (.inr (.inr (.inr .ack)), simDeliverSubCorruptRecvSetBit b sid bit s)

/-- Computable `sub sid (.inr .deliver)` handler for `C = {1}` (`≤ 5` calls). -/
@[expose] def simDeliverSubCorruptRecvWord (len : ℕ → ℕ) (κ : ℕ) (sid : ℕ)
    (s : StringOTSimWordState) :
    ProbOracleComp IdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR × StringOTSimWordState) :=
  (s.subAt sid).receiverChoice.elim (pure (.inr (.inr (.inr .ack)), s)) fun b =>
    simDeliverSubCorruptRecvSomeWord len κ sid b s

/-- Computable `sub sid (.inr .deliver)` handler for all `C` (`≤ 5` calls). -/
@[expose] def simDeliverSubWord (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (s : StringOTSimWordState) :
    ProbOracleComp IdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR × StringOTSimWordState) :=
  let l := len κ
  let M := stringOTHashInput len κ
  let N := stringOTCount len κ
  let prev := s.subAt sid
  if prev.delivered || prev.aborted then
    pure (.inr (.inr (.inr .ack)), s)
  else if sid < N then
    if (0 : Fin 2) ∈ C then
      if (1 : Fin 2) ∈ C then
        if prev.senderMsgs.isSome && prev.receiverChoice.isSome then
          pure (.inr (.inr (.inr .ack)),
            { s with sub := (sid, { prev with delivered := true }) :: s.sub })
        else pure (.inr (.inr (.inr .ack)), s)
      else
        if prev.senderMsgs.isNone then pure (.inr (.inr (.inr .ack)), s)
        else do
          let st ← queryIdealStatus
          if !st.receiverReady then return (.inr (.inr (.inr .ack)), s)
          else
            let s1 := { s with sub := (sid, { prev with delivered := true }) :: s.sub }
            if s1.allDelivered N && !s1.outerAborted && !s1.idealDelivered && !s1.idealAborted then
              match s1.effectiveRecvCipher with
              | some c => do
                let _ ← ProbOracleComp.query (spec := IdealNetSpec)
                  (.inl (0, .send (s1.extractMsgs N l M c)))
                let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
                return (.inr (.inr (.inr .ack)), { s1 with idealDelivered := true })
              | none => return (.inr (.inr (.inr .ack)), s1)
            else return (.inr (.inr (.inr .ack)), s1)
    else
      if (1 : Fin 2) ∈ C then
        simDeliverSubCorruptRecvWord len κ sid s
      else do
        let st ← queryIdealStatus
        if st.senderReady && st.receiverReady then
          let s1 := { s with sub := (sid, { prev with delivered := true }) :: s.sub }
          if s1.allDelivered N && s1.effectiveRecvCipher.isSome && !s1.outerAborted &&
              !s1.idealDelivered && !s1.idealAborted then do
            let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
            return (.inr (.inr (.inr .ack)), { s1 with idealDelivered := true })
          else return (.inr (.inr (.inr .ack)), s1)
        else return (.inr (.inr (.inr .ack)), s)
  else
    if (0 : Fin 2) ∈ C && (1 : Fin 2) ∈ C && prev.senderMsgs.isSome &&
        prev.receiverChoice.isSome then
      pure (.inr (.inr (.inr .ack)),
        { s with sub := (sid, { prev with delivered := true }) :: s.sub })
    else pure (.inr (.inr (.inr .ack)), s)

/-- Single-activation network handler for `stringOTSimWord`. -/
@[expose] def simHandleWord (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ) → StringOTSimWordState →
      ProbOracleComp IdealNetSpec
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR × StringOTSimWordState)
  | .inl _ => fun s => pure (.inl none, s)
  | .inr (.outer .readCipher) => simReadCipherWord len κ C
  | .inr (.outer .deliverCipher) => simDeliverCipherWord len κ C
  | .inr (.outer (.corruptCipher c)) => fun s =>
    let l := len κ
    let M := stringOTHashInput len κ
    let N := stringOTCount len κ
    if (0 : Fin 2) ∈ C && (1 : Fin 2) ∉ C && !s.outerAborted && s.effectiveRecvCipher.isNone then
      let s1 := { s with recvCipher := some c, recvFromSent := false }
      if s1.allDelivered N && !s1.idealDelivered && !s1.idealAborted then do
        let _ ← ProbOracleComp.query (spec := IdealNetSpec)
          (.inl (0, .send (s1.extractMsgs N l M c)))
        let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
        return (.inr (.inl .ack), { s1 with idealDelivered := true })
      else pure (.inr (.inl .ack), s1)
    else pure (.inr (.inl .ack), s)
  | .inr (.outer .abort) => fun s =>
    let N := stringOTCount len κ
    if (1 : Fin 2) ∈ C || s.outerAborted then pure (.inr (.inl .ack), s)
    else if s.allDelivered N && s.effectiveRecvCipher.isSome then pure (.inr (.inl .ack), s)
    else
      let s1 := { s with outerAborted := true }
      if !s1.idealDelivered && !s1.idealAborted then do
        let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .abort)
        return (.inr (.inl .ack), { s1 with idealAborted := true })
      else pure (.inr (.inl .ack), s1)
  | .inr (.sub sid (.inl (i, x))) => fun s =>
    if i ∈ C then
      let p := fotBoolInput i x (s.subAt sid)
      pure (.inr (.inr (.inl p.1)), { s with sub := (sid, p.2) :: s.sub })
    else pure (.inr (.inr (.inl none)), s)
  | .inr (.sub sid (.inr .query)) => fun s =>
    let N := stringOTCount len κ
    if sid < N && ((0 : Fin 2) ∉ C || (1 : Fin 2) ∉ C) then do
      let st ← queryIdealStatus
      let base := (s.subAt sid).status
      return (.inr (.inr (.inr (.status
        { base with
          senderReady := if (0 : Fin 2) ∉ C then st.senderReady else base.senderReady
          receiverReady :=
            if (1 : Fin 2) ∉ C then st.receiverReady else base.receiverReady }))), s)
    else pure (.inr (.inr (.inr (.status (s.subAt sid).status))), s)
  | .inr (.sub sid (.inr .abort)) => fun s =>
    let N := stringOTCount len κ
    let prev := s.subAt sid
    if prev.delivered then pure (.inr (.inr (.inr .ack)), s)
    else
      let s1 := { s with sub := (sid, { prev with aborted := true }) :: s.sub }
      if sid < N && (1 : Fin 2) ∉ C && !s1.idealDelivered && !s1.idealAborted then do
        let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .abort)
        return (.inr (.inr (.inr .ack)), { s1 with idealAborted := true })
      else pure (.inr (.inr (.inr .ack)), s1)
  | .inr (.sub sid (.inr .deliver)) => simDeliverSubWord len κ C sid

end StringOTSimWord.Internal

/-- Computable, constant-budget (`≤ 8` calls per activation) word-state straight-line
dummy-adversary simulator counterpart of `stringOTSim len`. -/
@[expose] def stringOTSimWord (len : ℕ → ℕ) :
    Adversary 2
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) :=
  fun κ C =>
    { State := StringOTSimWordState
      init := pure {}
      handle := simHandleWord len κ C }

private theorem mapUniformBits_qb (n : ℕ) (f : List Bool → List Bool) :
    OracleComp.IsQueryBounded
      (ProbOracleComp.sample (spec := IdealNetSpec) (f <$> uniformBits n)) 1 :=
  Machine.isQueryBounded_sample <|
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (uniformBits_isQueryBounded n)

private theorem simReadCipherWord_qb (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : StringOTSimWordState) :
    OracleComp.IsQueryBounded (simReadCipherWord len κ C s) 8 := by
  have hub m := Machine.isQueryBounded_sample (I := IdealNetSpec) (uniformBits_isQueryBounded m)
  have hcr : ∀ s0 s1, OracleComp.IsQueryBounded (simReadCipherCorruptRecvWord len κ s0 s1 s) 5 :=
    fun s0 s1 => by
      dsimp only [simReadCipherCorruptRecvWord]
      refine isQueryBounded_ite ?_ (isQueryBounded_ite ?_ (isQueryBounded_ite ?_ ?_))
      · exact isQueryBounded_bind_sub (hub _) fun _ =>
          isQueryBounded_bind_sub (hub _) fun _ => .pure _ _
      · exact isQueryBounded_bind_sub (extractIdealMsg_isQueryBounded _) fun _ =>
          isQueryBounded_bind_sub (mapUniformBits_qb _ _) fun _ =>
            isQueryBounded_bind_sub (hub _) fun _ => .pure _ _
      · exact isQueryBounded_bind_sub (extractIdealMsg_isQueryBounded _) fun _ =>
          isQueryBounded_bind_sub (mapUniformBits_qb _ _) fun _ =>
            isQueryBounded_bind_sub (hub _) fun _ => .pure _ _
      · exact isQueryBounded_bind_sub (hub _) fun _ =>
          isQueryBounded_bind_sub (hub _) fun _ => .pure _ _
  dsimp only [simReadCipherWord]
  exact isQueryBounded_ite (.pure _ _) <| isQueryBounded_bind_sub queryIdealStatus_isQueryBounded
    fun _ => isQueryBounded_ite (.pure _ _) <| isQueryBounded_bind_sub (hub _) fun s0 =>
      isQueryBounded_bind_sub (hub _) fun s1 =>
        isQueryBounded_ite
          (isQueryBounded_bind_sub (hub _) fun _ =>
            isQueryBounded_bind_sub (hub _) fun _ => .pure _ _)
          (hcr s0 s1)

private theorem simDeliverSubWord_qb (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (s : StringOTSimWordState) :
    OracleComp.IsQueryBounded (simDeliverSubWord len κ C sid s) 5 := by
  have hbit := Machine.isQueryBounded_sample (I := IdealNetSpec) unifBool_isQueryBounded
  have hq : ∀ x, OracleComp.IsQueryBounded (ProbOracleComp.query (spec := IdealNetSpec) x) 1 :=
    fun _ => OracleComp.IsCostBounded.query _
  have hcr : OracleComp.IsQueryBounded (simDeliverSubCorruptRecvWord len κ sid s) 5 := by
    dsimp only [simDeliverSubCorruptRecvWord, simDeliverSubCorruptRecvSomeWord,
      simDeliverSubCorruptRecvNoneExtWord]
    cases (s.subAt sid).receiverChoice with
    | none => exact .pure _ _
    | some b =>
      refine isQueryBounded_bind_sub queryIdealStatus_isQueryBounded fun _ =>
        isQueryBounded_ite (.pure _ _) ?_
      rcases s.sentCipher with _ | c
      · exact isQueryBounded_bind_sub hbit fun _ => .pure _ _
      · rcases s.extracted with _ | ⟨_, _⟩
        · refine isQueryBounded_ite (isQueryBounded_bind_sub hbit fun _ => .pure _ _)
            (isQueryBounded_bind_sub (extractIdealMsg_isQueryBounded b) fun _ => ?_)
          exact isQueryBounded_ite (isQueryBounded_bind_sub (mapUniformBits_qb _ _) fun _ =>
            .pure _ _) (.pure _ _)
        · exact isQueryBounded_ite (.pure _ _) (isQueryBounded_bind_sub hbit fun _ => .pure _ _)
  dsimp only [simDeliverSubWord]
  refine isQueryBounded_ite (.pure _ _) <|
    isQueryBounded_ite ?_ (isQueryBounded_ite (.pure _ _) (.pure _ _))
  refine isQueryBounded_ite (isQueryBounded_ite (isQueryBounded_ite (.pure _ _) (.pure _ _)) ?_)
    (isQueryBounded_ite hcr ?_)
  · refine isQueryBounded_ite (.pure _ _) <| isQueryBounded_bind_sub queryIdealStatus_isQueryBounded
      fun _ => isQueryBounded_ite (.pure _ _) <| isQueryBounded_ite ?_ (.pure _ _)
    split
    · exact isQueryBounded_bind_sub (hq _) fun _ =>
        isQueryBounded_bind_sub (hq _) fun _ => .pure _ _
    · exact .pure _ _
  · exact isQueryBounded_bind_sub queryIdealStatus_isQueryBounded fun _ =>
      isQueryBounded_ite (isQueryBounded_ite (isQueryBounded_bind_sub (hq _) fun _ => .pure _ _)
        (.pure _ _)) (.pure _ _)

/-- `stringOTSimWord len` makes at most `8` oracle calls and private samples per activation,
uniformly in `len`, `κ`, and `C`. -/
theorem stringOTSimWord_polyBounded (len : ℕ → ℕ) : (stringOTSimWord len).PolyBounded 8 := by
  intro κ C
  rw [Polynomial.eval_ofNat]
  have hq : ∀ x, OracleComp.IsQueryBounded (ProbOracleComp.query (spec := IdealNetSpec) x) 1 :=
    fun _ => OracleComp.IsCostBounded.query _
  refine ⟨.pure _ _, fun q (s : StringOTSimWordState) => ?_⟩
  rcases q with _ | (⟨⟩ | ⟨⟩ | _ | ⟨⟩) | ⟨sid, _ | (⟨⟩ | ⟨⟩ | ⟨⟩)⟩ <;>
    dsimp only [stringOTSimWord, simHandleWord, simDeliverCipherWord, StateT.run]
  · exact .pure _ _
  · exact simReadCipherWord_qb len κ C s
  · exact isQueryBounded_ite (isQueryBounded_ite (isQueryBounded_ite
      (isQueryBounded_bind_sub (hq _) fun _ => .pure _ _) (.pure _ _)) (.pure _ _)) (.pure _ _)
  · exact isQueryBounded_ite (isQueryBounded_ite
      (isQueryBounded_bind_sub (hq _) fun _ => isQueryBounded_bind_sub (hq _) fun _ => .pure _ _)
      (.pure _ _)) (.pure _ _)
  · exact isQueryBounded_ite (.pure _ _) (isQueryBounded_ite (.pure _ _) (isQueryBounded_ite
      (isQueryBounded_bind_sub (hq _) fun _ => .pure _ _) (.pure _ _)))
  · exact isQueryBounded_ite (.pure _ _) (.pure _ _)
  · exact isQueryBounded_ite (isQueryBounded_bind_sub queryIdealStatus_isQueryBounded fun _ =>
      .pure _ _) (.pure _ _)
  · exact (simDeliverSubWord_qb len κ C sid s).mono (by omega)
  · exact isQueryBounded_ite (.pure _ _)
      (isQueryBounded_ite (isQueryBounded_bind_sub (hq _) fun _ => .pure _ _) (.pure _ _))

end Cslib.Crypto.Protocols.UC

end
