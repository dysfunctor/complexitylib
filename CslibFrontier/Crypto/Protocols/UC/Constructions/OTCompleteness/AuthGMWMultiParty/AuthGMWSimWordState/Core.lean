/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSim
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.StateCodec

/-!
# Association-List Word State and Straight-Line Simulator `authGMWSimWord`

Defines the association-list word-state representation `AuthGMWSimWordState n`, its framed binary
encoding `encAuthGMWSimWordState n`, computable total decoder `authGMWSimWordStateDecoder n`,
abstraction map `AuthGMWSimWordState.toSimState c`, single-activation word handler, and
straight-line dummy-adversary UC simulator `authGMWSimWord n cap` mirroring `authGMWSim n cap`
(`AuthGMWMultiParty.AuthGMWSim`, #1212).

## State representation and reuse

`AuthGMWSimWordState n` reuses `AuthGMWWordState.HybridState n` (with `encHybridState n` /
`hybridStateDecoder n`), `MultiHComWordState`, and `Fin (pairCount n) → HComMulWordState` (encoded
unframed at the end via `encFinFn` / `Decoder.finFn`), plus prepend-only association lists
`pivotSacD`, `pivotSacV`, and `pivotOpenD` for the honest pivot party's lazily sampled bits.
All network ports (`authGMWIdealNetPort n` in `AuthGMWConcrete.lean`, `authGMWRealNetPort n` in
`AuthGMWWordState.Ports`) are reused without duplication. Exact UC execution equivalence is proved
in `AuthGMWSimWordState.Equiv`; uniform strict-PPT bounds remain follow-up work under #1212.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState`, `encAuthGMWSimWordState`,
  `authGMWSimWordStateDecoder`: word state and total binary codec (`[NeZero n]` for the decoder).
* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.toSimState`, `AuthGMWSimWordState.init`,
  `AuthGMWSimWordState.PairWF`: abstraction to `AuthGMWSimState n`, initial state, and pairwise
  credit invariant.
* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.simNetWord`, `simSubWord`,
  `Cslib.Crypto.Protocols.UC.authGMWSimWord`: single-activation word handlers and simulator.

## Scope and guarantees

All definitions live in this library's fixed-`n`, static-corruption, pull-based UC execution model
(`Execution.lean`, `HetMultiSession.lean`). `authGMWSimWord n cap` is defined for every `n : ℕ`
(including `n = 0` and `n = 1`); `authGMWSimWordStateDecoder n` requires `[NeZero n]` because
`Fin 0` is empty. No uniform strict-PPT certificate and no equivalence with interactive Turing
machine UC [Canetti2020] is claimed here.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability
open AuthGMWSim (IdealNetSpec edgeParty edgeCorrupt roleShare pivot? isPivot isPad1MulId
  wireVote openVote qIdealParty qIdealBack forCorrupt)
open AuthGMWWordState (HybridState PartyState wireOpAsInput wireOpAsAnd localShareWord
  syncSlotReady syncLocalBit allSyncVerified allSacVerified allOpenStarted)

/-! ### Word state, total codec, and abstraction -/

/-- Association-list word state mirroring `AuthGMWSimState n`, with `hm` placed last so the
pairwise `HComMulWordState` table is unframed under `encAuthGMWSimWordState n`. -/
@[ext]
structure AuthGMWSimWordState (n : ℕ) : Type where
  /-- Shadow outer hybrid word state (control flags, public sync transcript, non-pivot shares). -/
  st : HybridState n := {}
  /-- Simulated `d_{t, h₀}` openings `((w, t), d0)` sampled at `sacOpenD` (head wins). -/
  pivotSacD : List ((ℕ × ℕ) × Bool) := []
  /-- Simulated `v_{t, h₀}` openings `((w, t), v0)` programmed at `sacOpenV` (head wins). -/
  pivotSacV : List ((ℕ × ℕ) × Bool) := []
  /-- Simulated padded-opening bits `((w, r), d)` sampled at `sendOpen` to honest `r` (head
  wins). -/
  pivotOpenD : List ((ℕ × Fin n) × Bool) := []
  /-- Shadow `fMultiHCom n` word state. -/
  mh : MultiHComWordState
  /-- Shadow pairwise `fHComMul` word states indexed by `Fin (pairCount n)`. -/
  hm : Fin (pairCount n) → HComMulWordState

/-- Framed binary encoding of `AuthGMWSimWordState n`. -/
enc_structure encAuthGMWSimWordState (n : ℕ) : AuthGMWSimWordState n where
  st : (AuthGMWWordState.encHybridState n),
  pivotSacD : (encList (encProd (encProd encNat encNat) encBool)),
  pivotSacV : (encList (encProd (encProd encNat encNat) encBool)),
  pivotOpenD : (encList (encProd (encProd encNat (encFinEnum (Fin n))) encBool)),
  mh : encMultiHComWordState,
  hm : (encFinFn (pairCount n) encHComMulWordState)

/-- Computable total decoder for `encAuthGMWSimWordState n` (`n ≥ 1`). -/
@[expose] def authGMWSimWordStateDecoder (n : ℕ) [NeZero n] :
    Decoder (encAuthGMWSimWordState n) :=
  let dSac := Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)
  let dOpen := Decoder.list ((Decoder.nat.pair (WordPort.finDecoder n)).pair Decoder.bool)
  ((AuthGMWWordState.hybridStateDecoder n).pair
    (dSac.pair (dSac.pair (dOpen.pair
      (multiHComWordStateDecoder.pair
        (Decoder.finFn (pairCount n) hcomMulWordStateDecoder)))))).map
    (fun ⟨st, sd, sv, od, mh, hm⟩ => ⟨st, sd, sv, od, mh, hm⟩)
    (fun s => (s.st, s.pivotSacD, s.pivotSacV, s.pivotOpenD, s.mh, s.hm))
    (fun _ => rfl) (fun _ => rfl)

namespace AuthGMWSimWordState

/-- Family of pairwise `HComMulWordState` instances across all unordered pairs of `Fin n`. -/
abbrev PairMapWord (n : ℕ) : Type := Fin (pairCount n) → HComMulWordState

/-- Interpret a pairwise `HComMulWordState` table as `AuthGMWSim.PairMap n`. -/
@[expose] def toPairMap {n : ℕ} (hm : PairMapWord n) : AuthGMWSim.PairMap n :=
  fun e => (hm e).toHComMulState

/-- Reachable prepaid-credit invariant across all pairwise `HComMulWordState` sessions. -/
@[expose] def PairWF {n : ℕ} (hm : PairMapWord n) : Prop := ∀ e : Fin (pairCount n), (hm e).WF

/-- Interpret `AuthGMWSimWordState n` as `AuthGMWSimState n` at wire capacity `c`. -/
@[expose] def toSimState {n : ℕ} (c : ℕ) (s : AuthGMWSimWordState n) : AuthGMWSimState n where
  st := s.st.toHybridState c
  mh := s.mh.toMultiHComState n
  hm := toPairMap s.hm
  pivotSacD k := (s.pivotSacD.lookup k).getD false
  pivotSacV k := (s.pivotSacV.lookup k).getD false
  pivotOpenD k := (s.pivotOpenD.lookup k).getD false

/-- Initial word state for `(n, κ, c, C)`, mirroring `AuthGMWSim.initState`. -/
@[expose] def init (n κ c : ℕ) (C : Finset (Fin n)) : AuthGMWSimWordState n :=
  { mh := MultiHComWordState.init (mpGMWMultiStride n κ * c)
    hm := fun e => HComMulWordState.init (1 + mpGMWPairStride κ * c) (edgeCorrupt C e) }

/-! ### Shadow `MultiHComWordState` and `HComMulWordState` helpers -/

/-- Read a committed bit from `MultiHComWordState`, defaulting to `false`. -/
@[expose] def mhBitWord {n : ℕ} (mh : MultiHComWordState) (k : Fin n) (id : ℕ) : Bool :=
  (mh.bits.lookup (k.val, id)).getD false

/-- Apply `MultiHComWordState.stepInput` and return only the reply. -/
@[expose] def mhReplyWord {n : ℕ} (mh : MultiHComWordState) (i : Fin n) (x : MultiHComInput n) :
    Option (MultiHComOutput n) :=
  (mh.stepInput i x).1

/-- Commit bit `b` at slot `id` in party `i`'s `MultiHComWordState` bank. -/
@[expose] def mhCommitWord {n : ℕ} (mh : MultiHComWordState) (i : Fin n) (id : ℕ) (b : Bool) :
    MultiHComWordState :=
  (mh.stepInput i (.commit id b)).2

/-- Record opened XOR value `v` for `ids` in party `i`'s `MultiHComWordState` bank. -/
@[expose] def mhSetOpenedWord {n : ℕ} (mh : MultiHComWordState) (i : Fin n) (ids : List ℕ)
    (v : Bool) : MultiHComWordState :=
  { mh with opened := ((i.val, ids), v) :: mh.opened }

/-- Commit party `i`'s `cross j` slot in `MultiHComWordState` for every peer `j ≠ i`. -/
@[expose] def mhCommitCrossAllWord {n : ℕ} (κ w : ℕ) (i : Fin n) (cross : Fin n → Bool)
    (mh : MultiHComWordState) : MultiHComWordState :=
  (List.finRange n).foldl (fun acc j =>
    if i ≠ j then mhCommitWord acc i (mpGMWMultiSlot n κ w (.cross j)) (cross j) else acc) mh

/-- Apply `HComMulWordState.stepInput` and return only the updated state. -/
@[expose] def hmStepWord (role : Fin 2) (x : HComMulInput) (s : HComMulWordState) :
    HComMulWordState :=
  (s.stepInput role x).2

/-- Query the pairwise `HComMulWordState` session `{i, j}` as `i` (`none` if `i = j`). -/
@[expose] def pairReplyWord {n : ℕ} (hm : PairMapWord n) (i j : Fin n) (x : HComMulInput) :
    Option HComMulOutput :=
  match findPair? i j with
  | some e => ((hm e).stepInput (pairRoleOf i j) x).1
  | none => none

/-- Read `i`'s computed multiplication share on edge `{i, j}` (`false` if `i = j` or absent). -/
@[expose] def pairMulShareWord {n : ℕ} (hm : PairMapWord n) (i j : Fin n) (mId : ℕ) : Bool :=
  match findPair? i j with
  | some e => match (hm e).flags.shares.lookup mId with
      | some uv => roleShare (pairRoleOf i j) uv
      | none => false
  | none => false

/-- Update the single pairwise session `{i, j}` using `i`'s role (no-op if `i = j`). -/
@[expose] def updPairWord {n : ℕ} (i j : Fin n)
    (g : Fin 2 → HComMulWordState → HComMulWordState) (hm : PairMapWord n) : PairMapWord n :=
  match findPair? i j with
  | some e => Function.update hm e (g (pairRoleOf i j) (hm e))
  | none => hm

/-- Update every pairwise session incident to `i` using `(role_i, peer)`. -/
@[expose] def applyPairPeersWord {n : ℕ} (i : Fin n)
    (g : Fin 2 → Fin n → HComMulWordState → HComMulWordState) (hm : PairMapWord n) :
    PairMapWord n :=
  fun e => match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
    | some role => g role (edgeParty e (1 - role)) (hm e)
    | none => hm e

/-! ### Pure peer collectors, readiness checks, and corrupt-error helpers -/

/-- Fold optional Boolean values across all peers `j ≠ i` with XOR (`none` if any is `none`). -/
@[expose] def foldOptXorPeersWord {n : ℕ} (i : Fin n) (f : Fin n → Option Bool) : Option Bool :=
  (List.finRange n).foldl (fun acc j =>
    if i ≠ j then match acc, f j with | some a, some b => some (a ^^ b) | _, _ => none
    else acc) (some false)

/-- Conjunction of `P j` across all peers `j ≠ i` in `List.finRange n` order. -/
@[expose] def allPeersWord {n : ℕ} (i : Fin n) (P : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun ok j => if i ≠ j then ok && P j else ok) true

/-- Word-state counterpart of `AuthGMWSim.collectPeerMHOpen`. -/
@[expose] def collectPeerMHOpenWord {n : ℕ} (mh : MultiHComWordState) (i : Fin n) (ids : List ℕ) :
    Option Bool :=
  foldOptXorPeersWord i fun j =>
    authGMWExtractMultiOpened j ids (mhReplyWord mh i (.queryOpen j ids))

/-- Word-state counterpart of `AuthGMWSim.collectPeerMul`. -/
@[expose] def collectPeerMulWord {n : ℕ} (hm : PairMapWord n) (i : Fin n) (mId : ℕ) : Option Bool :=
  foldOptXorPeersWord i fun j => authGMWExtractMulShare (pairReplyWord hm i j (.queryMul mId))

/-- Word-state counterpart of `AuthGMWSim.collectPeerMulPairXor`. -/
@[expose] def collectPeerMulPairXorWord {n : ℕ} (hm : PairMapWord n) (i : Fin n) (m1 m2 : ℕ) :
    Option Bool :=
  foldOptXorPeersWord i fun j =>
    match authGMWExtractMulShare (pairReplyWord hm i j (.queryMul m1)),
        authGMWExtractMulShare (pairReplyWord hm i j (.queryMul m2)) with
    | some u1, some u2 => some (u1 ^^ u2)
    | _, _ => none

/-- Word-state counterpart of `AuthGMWSim.collectPeerCross`. -/
@[expose] def collectPeerCrossWord {n : ℕ} (hm : PairMapWord n) (i : Fin n) (m1 m2 : ℕ) :
    Bool × (Fin n → Bool) :=
  (List.finRange n).foldl (fun (acc : Bool × (Fin n → Bool)) j =>
    if i ≠ j then
      match authGMWExtractMulShare (pairReplyWord hm i j (.queryMul m1)),
          authGMWExtractMulShare (pairReplyWord hm i j (.queryMul m2)) with
      | some u1, some u2 => (acc.1, Function.update acc.2 j (u1 ^^ u2))
      | _, _ => (false, acc.2)
    else acc) (true, fun _ => false)

/-- Word-state counterpart of `AuthGMWSim.collectPeerOpen`. -/
@[expose] def collectPeerOpenWord {n : ℕ} (κ w : ℕ) (hm : PairMapWord n) (r : Fin n) :
    Option Bool :=
  foldOptXorPeersWord r fun j =>
    let rRole := pairRoleOf r j
    match authGMWExtractMulShare (pairReplyWord hm r j (.queryMul (mpGMWMulId κ w (.pad rRole)))),
        authGMWExtractPairOpened (mpGMWPairLinOpen κ w rRole)
          (pairReplyWord hm r j (.queryOpen (mpGMWPairLinOpen κ w rRole))) with
    | some pad, some d => some (d ^^ pad)
    | _, _ => none

/-- Word-state counterpart of `AuthGMWSim.sacCommitCoinOk`. -/
@[expose] def sacCommitCoinOkWord {n : ℕ} (κ w t : ℕ) (i : Fin n) (p : PartyState n)
    (mh : MultiHComWordState) : Bool :=
  allPeersWord i fun j =>
    let s1 := mpGMWMultiSlot n κ w .share
    let s2 := mpGMWMultiSlot n κ w (.sacMask t)
    let s3 := mpGMWMultiSlot n κ w (.sacProd t)
    allSyncVerified κ p j i (.sacMask t) w &&
      decide (mhReplyWord mh i (.queryCommit j s1) = some (.committed j s1)) &&
      decide (mhReplyWord mh i (.queryCommit j s2) = some (.committed j s2)) &&
      decide (mhReplyWord mh i (.queryCommit j s3) = some (.committed j s3))

/-- Word-state counterpart of `AuthGMWSim.sacOpenCoinOk`. -/
@[expose] def sacOpenCoinOkWord {n : ℕ} (κ w t : ℕ) (i : Fin n) (mh : MultiHComWordState) : Bool :=
  allPeersWord i fun j =>
    let sc := mpGMWMultiSlot n κ w (.sacCoin t)
    decide (mhReplyWord mh i (.queryCommit j sc) = some (.committed j sc))

/-- Word-state counterpart of `AuthGMWSim.checkPeerWirePure`. -/
@[expose] def checkPeerWireWord {n : ℕ} (κ : ℕ) (i j : Fin n) (p : PartyState n)
    (mh : MultiHComWordState) (hm : PairMapWord n) (w : ℕ) (op : AuthGMWWireOp n) : Bool :=
  if !allSyncVerified κ p j i .share w then false
  else match wireOpAsInput (some op) with
    | some owner =>
      let okCom := decide (mhReplyWord mh i (.queryCommit j (mpGMWMultiSlot n κ w .share)) =
        some (.committed j (mpGMWMultiSlot n κ w .share)))
      if i = owner then
        okCom && decide (pairReplyWord hm i j (.queryOpen (mpGMWPairLinIn κ w)) =
          some (.openedLin (mpGMWPairLinIn κ w) false))
      else okCom
    | none => match wireOpAsAnd (some op) with
      | some (w₁, w₂) =>
        if allSyncVerified κ p j i .locAnd w && allSyncVerified κ p j i .cross w then
          let ra := pairReplyWord hm i j (.queryAnd (mpGMWPairSlot κ w₁ .share)
            (mpGMWPairSlot κ w₂ .share) (mpGMWPairSlot κ w .locAnd))
          let rx := pairReplyWord hm i j (.queryOpen (mpGMWPairLinCross κ w))
          let rm := mhReplyWord mh i (.queryOpen j (mpGMWLinAnd κ w j))
          decide (ra = some (.andVerified (pairRoleOf j i) (mpGMWPairSlot κ w₁ .share)
              (mpGMWPairSlot κ w₂ .share) (mpGMWPairSlot κ w .locAnd))) &&
            decide (rx = some (.openedLin (mpGMWPairLinCross κ w) false)) &&
            decide (rm = some (.openedLin j (mpGMWLinAnd κ w j) false))
        else false
      | none => match mpGMWGateOpen κ j w op with
        | some (ids, exp) =>
          decide (mhReplyWord mh i (.queryOpen j ids) = some (.openedLin j ids exp))
        | none => false

/-- Word-state counterpart of `AuthGMWSim.partyCanFinalizePure`. -/
@[expose] def partyCanFinalizeWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (p : PartyState n) (mh : MultiHComWordState) (hm : PairMapWord n) (w : ℕ)
    (op : AuthGMWWireOp n) : Bool :=
  let sacOk := if (wireOpAsAnd (some op)).isSome then allSacVerified κ p w else true
  if i ∈ C then true
  else if decide (w < c) && !p.openSt.aborted && !p.wire.ready.contains w &&
      (p.wire.share.lookup w).isSome && sacOk && decide (p.wireCmdAt c w = some op) then
    allPeersWord i fun j => checkPeerWireWord κ i j p mh hm w op
  else false

/-- Word-state counterpart of `AuthGMWSim.canFinalizePure`. -/
@[expose] def canFinalizeWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (st : HybridState n)
    (mh : MultiHComWordState) (hm : PairMapWord n) (w : ℕ) (op : AuthGMWWireOp n) : Bool :=
  (List.finRange n).foldl
    (fun ok i => ok && partyCanFinalizeWord κ c C i (st.party i) mh hm w op) true

/-- Word-state counterpart of `AuthGMWSim.syncChalReady`. -/
@[expose] def syncChalReadyWord {n : ℕ} (κ : ℕ) (sk : AuthGMWSyncKey n) (mh : MultiHComWordState)
    (hm : PairMapWord n) : Bool :=
  let md := mpGMWMultiSlot n κ sk.wire (sk.kind.multiSlot sk.verifier)
  let mm := mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)
  let pd := mpGMWPairSlot κ sk.wire sk.kind.pairSlot
  let pm := mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)
  decide (mhReplyWord mh sk.verifier (.queryCommit sk.sender md) =
      some (.committed sk.sender md)) &&
    decide (mhReplyWord mh sk.verifier (.queryCommit sk.sender mm) =
      some (.committed sk.sender mm)) &&
    decide (pairReplyWord hm sk.verifier sk.sender (.queryCommit pd) = some (.committed pd)) &&
    decide (pairReplyWord hm sk.verifier sk.sender (.queryCommit pm) = some (.committed pm))

/-- Word-state counterpart of `AuthGMWSim.syncVerReady`. -/
@[expose] def syncVerReadyWord {n : ℕ} (κ : ℕ) (sk : AuthGMWSyncKey n) (ch z : Bool)
    (mh : MultiHComWordState) (hm : PairMapWord n) : Bool :=
  let mIds := mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch
  let pIds := mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch
  decide (mhReplyWord mh sk.verifier (.queryOpen sk.sender mIds) =
      some (.openedLin sk.sender mIds z)) &&
    decide (pairReplyWord hm sk.verifier sk.sender (.queryOpen pIds) = some (.openedLin pIds z))

/-- Word-state counterpart of `AuthGMWSim.corruptExpectedCross`. -/
@[expose] def corruptExpectedCrossWord {n : ℕ} (C : Finset (Fin n)) (x y : Fin n → Bool)
    (hm : PairMapWord n) (m1 m2 : ℕ) (k j : Fin n) : Bool :=
  if k ≠ j then
    if j ∈ C then if k < j then (x k && y j) ^^ (y k && x j) else false
    else pairMulShareWord hm k j m1 ^^ pairMulShareWord hm k j m2
  else false

/-- Word-state counterpart of `AuthGMWSim.corruptMulDelta`. -/
@[expose] def corruptMulDeltaWord {n : ℕ} (C : Finset (Fin n)) (x y z : Fin n → Bool)
    (hm : PairMapWord n) (m1 m2 : ℕ) : Bool :=
  ((List.finRange n).filter (· ∈ C)).foldl (fun acc k =>
    acc ^^ (z k ^^ ((x k && y k) ^^ xorPeers k (corruptExpectedCrossWord C x y hm m1 m2 k)))) false

/-- Word-state counterpart of `AuthGMWSim.sacDeltaZ`. -/
@[expose] def sacDeltaZWord {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (mh : MultiHComWordState)
    (hm : PairMapWord n) (w w₁ w₂ : ℕ) : Bool :=
  corruptMulDeltaWord C (fun k => mhBitWord mh k (mpGMWMultiSlot n κ w₁ .share))
    (fun k => mhBitWord mh k (mpGMWMultiSlot n κ w₂ .share))
    (fun k => mhBitWord mh k (mpGMWMultiSlot n κ w .share))
    hm (mpGMWMulId κ w .ab) (mpGMWMulId κ w .ba)

/-- Word-state counterpart of `AuthGMWSim.sacDeltaC`. -/
@[expose] def sacDeltaCWord {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (mh : MultiHComWordState)
    (hm : PairMapWord n) (w w₂ t : ℕ) : Bool :=
  corruptMulDeltaWord C (fun k => mhBitWord mh k (mpGMWMultiSlot n κ w (.sacMask t)))
    (fun k => mhBitWord mh k (mpGMWMultiSlot n κ w₂ .share))
    (fun k => mhBitWord mh k (mpGMWMultiSlot n κ w (.sacProd t)))
    hm (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t))

/-- Word-state counterpart of `AuthGMWSim.pivotSacVVal`. -/
@[expose] def pivotSacVValWord {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (mh : MultiHComWordState) (hm : PairMapWord n) (w w₁ w₂ t : ℕ) (e d : Bool) : Bool :=
  xorPeers h₀ (fun k => mh.xorBits k.val (mpGMWSacVIds n κ w w₂ t e d)) ^^
    sacDeltaCWord κ C mh hm w w₂ t ^^ (e && sacDeltaZWord κ C mh hm w w₁ w₂)

/-- Word-state counterpart of `AuthGMWSim.extractCorruptInput`. -/
@[expose] def extractCorruptInputWord {n : ℕ} (κ : ℕ) (h₀ owner : Fin n) (mh : MultiHComWordState)
    (hm : PairMapWord n) (w : ℕ) : Bool :=
  pairMulShareWord hm owner h₀ (mpGMWMulId κ w .input) ^^
    xorPeers h₀ (fun k => mhBitWord mh k (mpGMWMultiSlot n κ w .share))

/-- Word-state counterpart of `AuthGMWSim.corruptWireVote`. -/
@[expose] def corruptWireVoteWord {n : ℕ} (κ : ℕ) (h₀ j : Fin n) (mh : MultiHComWordState)
    (hm : PairMapWord n) (w : ℕ) : AuthGMWWireOp n → AuthGMWInput n
  | .input owner =>
    .commitInput w owner (if j = owner then extractCorruptInputWord κ h₀ owner mh hm w else false)
  | .gate g => .gate w g

/-! ### Simulated pairwise `HComMulWordState` backdoor and routed handler -/

/-- Deterministic `computeMul` update with explicit coin `coin`, matching
`AuthGMWSim.simPairBackdoor` (deferred `(false, false)` on `.pad 1` for both-honest pivot edges,
and `(coin ^^ (a && b), coin)` for all other both-honest edges). -/
@[expose] def simPairComputeMulWith {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (e : Fin (pairCount n))
    (coin : Bool) (mId : ℕ) (corruptShare : Bool) (s : HComMulWordState) : HComMulWordState :=
  if decide (mId < s.cap) && (s.flags.shares.lookup mId).isNone && s.canComputeMul mId then
    match s.req0.lookup mId, s.req1.lookup mId with
    | some sp0, some sp1 =>
      if sp0 = sp1 then
        match s.hcomAnd.hcom.bank0.bits.lookup sp0.idA,
            s.hcomAnd.hcom.bank1.bits.lookup sp0.idB with
        | some a, some b =>
          let uv :=
            if !s.corrupt0 && !s.corrupt1 then
              if isPivot C (pair0 e) && isPad1MulId κ mId then (false, false)
              else (coin ^^ (a && b), coin)
            else if s.corrupt0 then (corruptShare, corruptShare ^^ (a && b))
            else (corruptShare ^^ (a && b), corruptShare)
          s.addShares mId uv
        | _, _ => s
      else s
    | _, _ => s
  else s

/-- Word-state counterpart of `AuthGMWSim.simPairBackdoor`. -/
@[expose] def simPairBackdoorWord {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (e : Fin (pairCount n))
    (q : HComMulBackdoor) (s : HComMulWordState) : ProbComp (HComMulBackR × HComMulWordState) :=
  match q with
  | .computeMul mId cs =>
    if !s.corrupt0 && !s.corrupt1 && !(isPivot C (pair0 e) && isPad1MulId κ mId) then do
      let v ← unifBool; pure (.ack, simPairComputeMulWith κ C e v mId cs s)
    else pure (.ack, simPairComputeMulWith κ C e false mId cs s)
  | _ => pure (s.stepBackdoorWith false q)

/-- Word-state counterpart of `AuthGMWSim.simPairRouted`. -/
@[expose] def simPairRoutedWord {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (e : Fin (pairCount n))
    (subQ : RoutedNetQ n HComMulInput HComMulBackdoor) (s : HComMulWordState) :
    ProbComp (RoutedNetR HComMulOutput HComMulBackR × HComMulWordState) :=
  match subQ with
  | .inl (i, x) =>
    if i ∈ C then match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
      | some role => let res := s.stepInput role x; pure (.inl res.1, res.2)
      | none => pure (.inl none, s)
    else pure (.inl none, s)
  | .inr bq => do let res ← simPairBackdoorWord κ C e bq s; pure (.inr res.1, res.2)

/-! ### Outer-network and subroutine word-state transitions -/

/-- Word-state `initZero` update. -/
@[expose] def simInitZeroWord {n : ℕ} (C : Finset (Fin n)) (i : Fin n)
    (s : AuthGMWSimWordState n) : AuthGMWSimWordState n :=
  if i ∈ C then s
  else let ws := (s.st.party i).wire
    if !ws.zeroCommitted then
      { s with st := s.st.updWire i { ws with zeroCommitted := true }
               hm := applyPairPeersWord i
                 (fun role _ => hmStepWord role (.commit mpGMWPairZero false)) s.hm }
    else s

/-- Word-state counterpart of `AuthGMWSim.simStartWireBody`. -/
@[expose] def simStartWireBodyWord {n : ℕ} (κ : ℕ) (i : Fin n) (w : ℕ) (op : AuthGMWWireOp n)
    (s : AuthGMWSimWordState n) : AuthGMWSimWordState n :=
  let p := s.st.party i
  let wsBase := { p.wire with wireCmd := (w, op) :: p.wire.wireCmd, started := w :: p.wire.started }
  match wireOpAsInput (some op) with
  | some owner =>
    if p.wire.zeroCommitted then
      let req := HComMulInput.reqMul (mpGMWMulId κ w .input) (mpGMWSpecIn κ w)
      let hm' := if i = owner then applyPairPeersWord i (fun role _ => hmStepWord role req) s.hm
        else updPairWord i owner (fun role => hmStepWord role req) s.hm
      { s with st := s.st.updWire i wsBase, hm := hm' }
    else s
  | none => match wireOpAsAnd (some op) with
    | some (w₁, w₂) =>
      let loc := (p.wire.share.lookup w₁).getD false && (p.wire.share.lookup w₂).getD false
      let mh' := mhCommitWord s.mh i (mpGMWMultiSlot n κ w .locAnd) loc
      let hm' := applyPairPeersWord i (fun role _ h =>
        let h1 := hmStepWord role (.commit (mpGMWPairSlot κ w .locAnd) loc) h
        let h2 := HComMulWordState.simProveAnd role (mpGMWPairSlot κ w₁ .share)
          (mpGMWPairSlot κ w₂ .share) (mpGMWPairSlot κ w .locAnd) h1
        let h3 := hmStepWord role (.reqMul (mpGMWMulId κ w .ab) (mpGMWSpecAB κ w w₁ w₂)) h2
        hmStepWord role (.reqMul (mpGMWMulId κ w .ba) (mpGMWSpecBA κ w w₁ w₂)) h3) s.hm
      { s with st := s.st.updWire i { wsBase with locAnd := (w, loc) :: p.wire.locAnd }
               mh := mh', hm := hm' }
    | none =>
      let sh := localShareWord i p.wire.share op
      let mh1 := mhCommitWord s.mh i (mpGMWMultiSlot n κ w .share) sh
      let hm' := applyPairPeersWord i
        (fun role _ => hmStepWord role (.commit (mpGMWPairSlot κ w .share) sh)) s.hm
      let mh' := match mpGMWGateOpen κ i w op with
        | some (ids, exp) => mhSetOpenedWord mh1 i ids exp
        | none => mh1
      { s with st := s.st.updWire i { wsBase with share := (w, sh) :: p.wire.share }
               mh := mh', hm := hm' }

/-- Word-state `startWire` handler. -/
@[expose] def simStartWireWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w : ℕ)
    (op : AuthGMWWireOp n) (s : AuthGMWSimWordState n) :
    ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n) :=
  if i ∈ C then pure s
  else let p := s.st.party i
    if decide (w < c) && !p.openSt.aborted && !p.wire.started.contains w &&
        op.depsReady p.wire.ready then do
      let br ← qIdealBack (.queryWire w op)
      pure (if wireVote i br then simStartWireBodyWord κ i w op s else s)
    else pure s

/-- Word-state counterpart of `AuthGMWSim.simFinishInput`. -/
@[expose] def simFinishInputWord {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    (s : AuthGMWSimWordState n) : AuthGMWSimWordState n :=
  let p := s.st.party i
  if decide (w < c) && !p.openSt.aborted && p.wire.started.contains w &&
      !(p.wire.share.lookup w).isSome then
    match wireOpAsInput (p.wireCmdAt c w) with
    | some owner =>
      if i = owner then match collectPeerMulWord s.hm i (mpGMWMulId κ w .input) with
        | some maskXor =>
          { s with st := s.st.updShare i w maskXor
                   mh := mhCommitWord s.mh i (mpGMWMultiSlot n κ w .share) maskXor
                   hm := applyPairPeersWord i (fun role _ =>
                     hmStepWord role (.commit (mpGMWPairSlot κ w .share) maskXor)) s.hm }
        | none => s
      else match authGMWExtractMulShare
            (pairReplyWord s.hm i owner (.queryMul (mpGMWMulId κ w .input))) with
        | some r =>
          let hm1 := applyPairPeersWord i
            (fun role _ => hmStepWord role (.commit (mpGMWPairSlot κ w .share) r)) s.hm
          let hm2 := updPairWord i owner
            (fun role h => h.setBankOpened role (mpGMWPairLinIn κ w) false) hm1
          { s with st := s.st.updShare i w r
                   mh := mhCommitWord s.mh i (mpGMWMultiSlot n κ w .share) r, hm := hm2 }
        | none => s
    | none => s
  else s

/-- Word-state counterpart of `AuthGMWSim.simFinishAnd`. -/
@[expose] def simFinishAndWord {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    (s : AuthGMWSimWordState n) : AuthGMWSimWordState n :=
  let p := s.st.party i
  if decide (w < c) && !p.openSt.aborted && p.wire.started.contains w &&
      !(p.wire.share.lookup w).isSome then
    match wireOpAsAnd (p.wireCmdAt c w) with
    | some _ =>
      let collected := collectPeerCrossWord s.hm i (mpGMWMulId κ w .ab) (mpGMWMulId κ w .ba)
      if collected.1 then
        let cross := collected.2
        let mh1 := mhCommitCrossAllWord κ w i cross s.mh
        let hm1 := applyPairPeersWord i (fun role j h =>
          (hmStepWord role (.commit (mpGMWPairSlot κ w .cross) (cross j)) h).setBankOpened
            role (mpGMWPairLinCross κ w) false) s.hm
        let sh := (p.wire.locAnd.lookup w).getD false ^^ xorPeers i cross
        let mh2 := mhSetOpenedWord (mhCommitWord mh1 i (mpGMWMultiSlot n κ w .share) sh)
          i (mpGMWLinAnd κ w i) false
        let hm2 := applyPairPeersWord i
          (fun role _ => hmStepWord role (.commit (mpGMWPairSlot κ w .share) sh)) hm1
        { s with st := s.st.updWire i { p.wire with
                   share := (w, sh) :: p.wire.share, crossShare := (w, cross) :: p.wire.crossShare }
                 mh := mh2, hm := hm2 }
      else s
    | none => s
  else s

/-- Word-state counterpart of `AuthGMWSim.simSacStartBody`. -/
@[expose] def simSacStartBodyWord {n : ℕ} (κ : ℕ) (i : Fin n) (w w₂ t : ℕ) (a : Bool)
    (s : AuthGMWSimWordState n) : AuthGMWSimWordState n :=
  let p := s.st.party i
  let hm' := applyPairPeersWord i (fun role _ h =>
    let h1 := hmStepWord role (.commit (mpGMWPairSlot κ w (.sacMask t)) a) h
    let h2 := hmStepWord role (.reqMul (mpGMWMulId κ w (.sacAY t)) (mpGMWSpecSacAY κ w w₂ t)) h1
    hmStepWord role (.reqMul (mpGMWMulId κ w (.sacYA t)) (mpGMWSpecSacYA κ w w₂ t)) h2) s.hm
  { s with st := s.st.updSac i { p.sac with mask := ((w, t), a) :: p.sac.mask }
           mh := mhCommitWord s.mh i (mpGMWMultiSlot n κ w (.sacMask t)) a, hm := hm' }

/-- Word-state `sacStart` handler (honest caller `i`). -/
@[expose] def simSacStartWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (s : AuthGMWSimWordState n) : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n) :=
  let p := s.st.party i
  if decide (w < c) && decide (t < κ + 1) && !p.openSt.aborted && p.wire.started.contains w &&
      !(p.sac.mask.lookup (w, t)).isSome then
    match wireOpAsAnd (p.wireCmdAt c w) with
    | some (_, w₂) =>
      if isPivot C i then pure (simSacStartBodyWord κ i w w₂ t false s)
      else do let a ← ProbOracleComp.sample unifBool; pure (simSacStartBodyWord κ i w w₂ t a s)
    | none => pure s
  else pure s

/-- Word-state `sacFinishProd` pure update (honest caller `i`). -/
@[expose] def simSacFinishProdWord {n : ℕ} (κ c : ℕ) (i : Fin n) (w t : ℕ)
    (s : AuthGMWSimWordState n) : AuthGMWSimWordState n :=
  let p := s.st.party i
  if decide (w < c) && decide (t < κ + 1) && !p.openSt.aborted &&
      (p.sac.mask.lookup (w, t)).isSome && !(p.sac.prod.lookup (w, t)).isSome then
    match wireOpAsAnd (p.wireCmdAt c w) with
    | some (_, w₂) => match collectPeerMulPairXorWord s.hm i
          (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) with
      | some crossXor =>
        let cProd := ((p.sac.mask.lookup (w, t)).getD false &&
          (p.wire.share.lookup w₂).getD false) ^^ crossXor
        { s with st := s.st.updSac i { p.sac with prod := ((w, t), cProd) :: p.sac.prod }
                 mh := mhCommitWord s.mh i (mpGMWMultiSlot n κ w (.sacProd t)) cProd }
      | none => s
    | none => s
  else s

/-- Word-state `sacCommitCoin` handler (honest caller `i`). -/
@[expose] def simSacCommitCoinWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (s : AuthGMWSimWordState n) : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n) :=
  let p := s.st.party i
  if decide (w < c) && decide (t < κ + 1) && !p.openSt.aborted &&
      (p.wire.share.lookup w).isSome && (p.sac.prod.lookup (w, t)).isSome &&
      !(p.sac.coin.lookup (w, t)).isSome then
    match wireOpAsAnd (p.wireCmdAt c w) with
    | some _ =>
      if sacCommitCoinOkWord κ w t i p s.mh then
        let mk := fun eBit =>
          { s with st := s.st.updSac i { p.sac with coin := ((w, t), eBit) :: p.sac.coin }
                   mh := mhCommitWord s.mh i (mpGMWMultiSlot n κ w (.sacCoin t)) eBit }
        if isPivot C i then pure (mk false)
        else do let eBit ← ProbOracleComp.sample unifBool; pure (mk eBit)
      else pure s
    | none => pure s
  else pure s

/-- Word-state `sacOpenCoin` handler (honest caller `i`). -/
@[expose] def simSacOpenCoinWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (s : AuthGMWSimWordState n) : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n) :=
  let p := s.st.party i
  if decide (w < c) && decide (t < κ + 1) && !p.openSt.aborted &&
      (p.sac.coin.lookup (w, t)).isSome && !p.sac.coinOpened.contains (w, t) &&
      sacOpenCoinOkWord κ w t i s.mh then
    if isPivot C i then do
      let eBit ← ProbOracleComp.sample unifBool
      pure { s with st := s.st.updSac i { p.sac with
                      coinOpened := (w, t) :: p.sac.coinOpened
                      coin := ((w, t), eBit) :: p.sac.coin }
                    mh := mhSetOpenedWord s.mh i (mpGMWSacCoinIds n κ w t) eBit }
    else pure { s with st := s.st.updSac i { p.sac with coinOpened := (w, t) :: p.sac.coinOpened }
                       mh := mhSetOpenedWord s.mh i (mpGMWSacCoinIds n κ w t)
                         ((p.sac.coin.lookup (w, t)).getD false) }
  else pure s

/-- Word-state `sacOpenD` handler (honest caller `i`). -/
@[expose] def simSacOpenDWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (s : AuthGMWSimWordState n) : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n) :=
  let p := s.st.party i
  if decide (w < c) && decide (t < κ + 1) && !p.openSt.aborted &&
      p.sac.coinOpened.contains (w, t) && !(p.sac.dOpen.lookup (w, t)).isSome then
    match wireOpAsAnd (p.wireCmdAt c w) with
    | some (w₁, _) => match collectPeerMHOpenWord s.mh i (mpGMWSacCoinIds n κ w t) with
      | some peerE =>
        let e := (p.sac.coin.lookup (w, t)).getD false ^^ peerE
        let st' := s.st.updSac i { p.sac with dOpen := ((w, t), e) :: p.sac.dOpen }
        if isPivot C i then do
          let d0 ← ProbOracleComp.sample unifBool
          pure { s with st := st', mh := mhSetOpenedWord s.mh i (mpGMWSacDIds n κ w w₁ t e) d0
                        pivotSacD := ((w, t), d0) :: s.pivotSacD }
        else
          let di := (p.sac.mask.lookup (w, t)).getD false ^^
            (e && (p.wire.share.lookup w₁).getD false)
          pure { s with st := st', mh := mhSetOpenedWord s.mh i (mpGMWSacDIds n κ w w₁ t e) di }
      | none => pure s
    | none => pure s
  else pure s

/-- Word-state `sacOpenV` pure update (honest caller `i`). -/
@[expose] def simSacOpenVWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (s : AuthGMWSimWordState n) : AuthGMWSimWordState n :=
  let p := s.st.party i
  if decide (w < c) && decide (t < κ + 1) && !p.openSt.aborted &&
      (p.sac.dOpen.lookup (w, t)).isSome && !(p.sac.vOpen.lookup (w, t)).isSome then
    match wireOpAsAnd (p.wireCmdAt c w) with
    | some (w₁, w₂) =>
      let e := (p.sac.dOpen.lookup (w, t)).getD false
      match collectPeerMHOpenWord s.mh i (mpGMWSacDIds n κ w w₁ t e) with
      | some peerD =>
        if isPivot C i then
          let d := (s.pivotSacD.lookup (w, t)).getD false ^^ peerD
          let v0 := pivotSacVValWord κ C i s.mh s.hm w w₁ w₂ t e d
          { s with st := s.st.updSac i { p.sac with vOpen := ((w, t), d) :: p.sac.vOpen }
                   mh := mhSetOpenedWord s.mh i (mpGMWSacVIds n κ w w₂ t e d) v0
                   pivotSacV := ((w, t), v0) :: s.pivotSacV }
        else
          let d := (p.sac.mask.lookup (w, t)).getD false ^^
            (e && (p.wire.share.lookup w₁).getD false) ^^ peerD
          let vi := (p.sac.prod.lookup (w, t)).getD false ^^
            (e && (p.wire.share.lookup w).getD false) ^^ (d && (p.wire.share.lookup w₂).getD false)
          { s with st := s.st.updSac i { p.sac with vOpen := ((w, t), d) :: p.sac.vOpen }
                   mh := mhSetOpenedWord s.mh i (mpGMWSacVIds n κ w w₂ t e d) vi }
      | none => s
    | none => s
  else s

/-- Word-state `sacVerify` pure update (honest caller `i`). -/
@[expose] def simSacVerifyWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (s : AuthGMWSimWordState n) : AuthGMWSimWordState n :=
  let p := s.st.party i
  if decide (w < c) && decide (t < κ + 1) && !p.openSt.aborted &&
      (p.sac.vOpen.lookup (w, t)).isSome && !p.sac.verified.contains (w, t) then
    match wireOpAsAnd (p.wireCmdAt c w) with
    | some (_, w₂) =>
      let e := (p.sac.dOpen.lookup (w, t)).getD false
      let d := (p.sac.vOpen.lookup (w, t)).getD false
      match collectPeerMHOpenWord s.mh i (mpGMWSacVIds n κ w w₂ t e d) with
      | some peerV =>
        let vSelf := if isPivot C i then (s.pivotSacV.lookup (w, t)).getD false
          else (p.sac.prod.lookup (w, t)).getD false ^^
            (e && (p.wire.share.lookup w).getD false) ^^ (d && (p.wire.share.lookup w₂).getD false)
        if !(vSelf ^^ peerV) then
          { s with st := s.st.updSac i { p.sac with verified := (w, t) :: p.sac.verified } }
        else s
      | none => s
    | none => s
  else s

/-- Word-state counterpart of `AuthGMWSim.simSyncCommitBody`. -/
@[expose] def simSyncCommitBodyWord {n : ℕ} (κ : ℕ) (sk : AuthGMWSyncKey n) (r : Bool)
    (s : AuthGMWSimWordState n) : AuthGMWSimWordState n :=
  let p := s.st.party sk.sender
  { s with st := s.st.updParty sk.sender { p with syncMask := (sk, r) :: p.syncMask }
           mh := mhCommitWord s.mh sk.sender
             (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)) r
           hm := updPairWord sk.sender sk.verifier (fun role =>
             hmStepWord role (.commit (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) r)) s.hm }

/-- Word-state counterpart of `AuthGMWSim.simSyncRespondBody`. -/
@[expose] def simSyncRespondBodyWord {n : ℕ} (κ : ℕ) (sk : AuthGMWSyncKey n) (ch z : Bool)
    (s : AuthGMWSimWordState n) : AuthGMWSimWordState n :=
  { s with st := s.st.updSyncResp sk z
           mh := mhSetOpenedWord s.mh sk.sender
             (mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch) z
           hm := updPairWord sk.sender sk.verifier (fun role h =>
             h.setBankOpened role (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch) z) s.hm }

/-- Word-state `syncCommitMask` handler. -/
@[expose] def simSyncCommitMaskWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sk : AuthGMWSyncKey n)
    (s : AuthGMWSimWordState n) :
    ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × AuthGMWSimWordState n) :=
  if sk.sender ≠ sk.verifier then
    let p := s.st.party sk.sender
    if decide (sk.sender ∉ C) && sk.valid κ c && syncSlotReady c p sk.wire sk.kind &&
        !(p.syncMask.lookup sk).isSome then
      if isPivot C sk.sender then pure (.ack, simSyncCommitBodyWord κ sk false s)
      else do let r ← ProbOracleComp.sample unifBool; pure (.ack, simSyncCommitBodyWord κ sk r s)
    else pure (.ack, s)
  else pure (.ack, s)

/-- Word-state `syncChallenge` handler. -/
@[expose] def simSyncChallengeWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sk : AuthGMWSyncKey n)
    (cCorrupt : Bool) (s : AuthGMWSimWordState n) :
    ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × AuthGMWSimWordState n) :=
  if sk.verifier ≠ sk.sender then
    if sk.valid κ c && (s.st.pub.syncChallenge.lookup sk).isNone then
      if sk.verifier ∈ C then
        pure (.pubBit (some cCorrupt), { s with st := s.st.updSyncCh sk cCorrupt })
      else if syncChalReadyWord κ sk s.mh s.hm then do
        let ch ← ProbOracleComp.sample unifBool
        pure (.pubBit (some ch), { s with st := s.st.updSyncCh sk ch })
      else pure (.pubBit none, s)
    else pure (.pubBit (s.st.pub.syncChallenge.lookup sk), s)
  else pure (.pubBit none, s)

/-- Word-state `syncRespond` handler. -/
@[expose] def simSyncRespondWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sk : AuthGMWSyncKey n)
    (zCorrupt : Bool) (s : AuthGMWSimWordState n) :
    ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × AuthGMWSimWordState n) :=
  if sk.sender ≠ sk.verifier then
    if sk.valid κ c && (s.st.pub.syncResponse.lookup sk).isNone then
      match s.st.pub.syncChallenge.lookup sk with
      | some ch =>
        if sk.sender ∈ C then
          pure (.pubBit (some zCorrupt), { s with st := s.st.updSyncResp sk zCorrupt })
        else let p := s.st.party sk.sender
          if syncSlotReady c p sk.wire sk.kind && (p.syncMask.lookup sk).isSome then
            if isPivot C sk.sender then do
              let z ← ProbOracleComp.sample unifBool
              pure (.pubBit (some z), simSyncRespondBodyWord κ sk ch z s)
            else
              let z := (p.syncMask.lookup sk).getD false ^^
                (ch && syncLocalBit p sk.wire sk.verifier sk.kind)
              pure (.pubBit (some z), simSyncRespondBodyWord κ sk ch z s)
          else pure (.pubBit none, s)
      | none => pure (.pubBit none, s)
    else pure (.pubBit (s.st.pub.syncResponse.lookup sk), s)
  else pure (.pubBit none, s)

/-- Word-state `syncVerify` pure update. -/
@[expose] def simSyncVerifyWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sk : AuthGMWSyncKey n)
    (s : AuthGMWSimWordState n) : AuthGMWSimWordState n :=
  if sk.verifier ≠ sk.sender then
    let p := s.st.party sk.verifier
    if decide (sk.verifier ∉ C) && sk.valid κ c && !p.syncVerified.contains sk then
      match s.st.pub.syncChallenge.lookup sk, s.st.pub.syncResponse.lookup sk with
      | some ch, some z =>
        if syncVerReadyWord κ sk ch z s.mh s.hm then
          { s with st := s.st.updParty sk.verifier { p with syncVerified := sk :: p.syncVerified } }
        else s
      | _, _ => s
    else s
  else s

/-- Word-state counterpart of `AuthGMWSim.simSendOpenBody`. -/
@[expose] def simSendOpenBodyWord {n : ℕ} (κ : ℕ) (sender r : Fin n) (w : ℕ) (d : Bool)
    (s : AuthGMWSimWordState n) : AuthGMWSimWordState n :=
  let p := s.st.party sender
  let rRole := pairRoleOf r sender
  { s with st := s.st.updOpen sender { p.openSt with openSent := (w, r) :: p.openSt.openSent }
           hm := updPairWord sender r
             (fun role h => h.setBankOpened role (mpGMWPairLinOpen κ w rRole) d) s.hm }

/-- Word-state `startOpen` handler. -/
@[expose] def simStartOpenWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w : ℕ)
    (r : Fin n) (s : AuthGMWSimWordState n) :
    ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n) :=
  if i ∈ C then
    if decide (w < c) && !s.st.pub.openReady.contains (i, w, r) then
      pure { s with st := s.st.updOpenReady i w r }
    else pure s
  else let p := s.st.party i
    if decide (w < c) && !p.openSt.aborted && p.wire.ready.contains w && p.wire.zeroCommitted &&
        !p.openSt.openStarted.contains (w, r) then do
      let br ← qIdealBack (.queryOpen w r)
      if openVote i br then
        let st' := (s.st.updOpen i { p.openSt with openStarted := (w, r) :: p.openSt.openStarted })
          |>.updOpenReady i w r
        let hm' := if i = r then
            applyPairPeersWord i (fun role j => let rRole := pairRoleOf r j
              hmStepWord role (.reqMul (mpGMWMulId κ w (.pad rRole)) (mpGMWSpecPad κ w rRole))) s.hm
          else let rRole := pairRoleOf r i
            updPairWord i r (fun role =>
              hmStepWord role (.reqMul (mpGMWMulId κ w (.pad rRole)) (mpGMWSpecPad κ w rRole))) s.hm
        pure { s with st := st', hm := hm' }
      else pure s
    else pure s

/-- Word-state `sendOpen` handler. -/
@[expose] def simSendOpenWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sender : Fin n) (w : ℕ)
    (r : Fin n) (s : AuthGMWSimWordState n) :
    ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n) :=
  if sender ≠ r then
    if sender ∈ C then pure s
    else let p := s.st.party sender
      if decide (w < c) && !p.openSt.aborted && p.openSt.openStarted.contains (w, r) &&
          !p.openSt.openSent.contains (w, r) && allOpenStarted s.st.pub w r then
        let rRole := pairRoleOf r sender
        match authGMWExtractMulShare
            (pairReplyWord s.hm sender r (.queryMul (mpGMWMulId κ w (.pad rRole)))) with
        | some pad =>
          if isPivot C sender then
            if r ∈ C then do
              forCorrupt C fun _ => .openTo w r
              let _ ← qIdealBack (.deliverOpen w r)
              let out ← qIdealParty r (.queryOpen w)
              let v := match out with | some (.opened b) => b | _ => false
              let sh0 := v ^^ xorPeers sender
                (fun k => mhBitWord s.mh k (mpGMWMultiSlot n κ w .share))
              let rPad := pairMulShareWord s.hm r sender (mpGMWMulId κ w (.pad rRole))
              pure (simSendOpenBodyWord κ sender r w (sh0 ^^ rPad) s)
            else do
              let d ← ProbOracleComp.sample unifBool
              pure { simSendOpenBodyWord κ sender r w d s with
                     pivotOpenD := ((w, r), d) :: s.pivotOpenD }
          else
            pure (simSendOpenBodyWord κ sender r w ((p.wire.share.lookup w).getD false ^^ pad) s)
        | none => pure s
      else pure s
  else pure s

/-- Word-state `finalizeOpen` handler. -/
@[expose] def simFinalizeOpenWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (w : ℕ) (r : Fin n)
    (s : AuthGMWSimWordState n) : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n) :=
  if r ∈ C then pure s
  else let p := s.st.party r
    if decide (w < c) && !p.openSt.aborted && p.openSt.openStarted.contains (w, r) &&
        (p.openSt.opened.lookup w).isNone then
      match collectPeerOpenWord κ w s.hm r with
      | some _ => do
        forCorrupt C fun _ => .openTo w r
        let _ ← qIdealBack (.deliverOpen w r)
        pure { s with
          st := s.st.updOpen r { p.openSt with opened := (w, false) :: p.openSt.opened } }
      | none => pure s
    else pure s

/-- Word-state `finalizeWire` handler. -/
@[expose] def simFinalizeWireWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (w : ℕ)
    (op : AuthGMWWireOp n) (s : AuthGMWSimWordState n) :
    ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n) :=
  match pivot? C with
  | none => pure s
  | some h₀ =>
    if canFinalizeWord κ c C s.st s.mh s.hm w op then do
      forCorrupt C fun j => corruptWireVoteWord κ h₀ j s.mh s.hm w op
      let _ ← qIdealBack (.deliverWire w op)
      pure { s with st := s.st.setReadyAll C w }
    else pure s

/-- Word-state `abort` handler. -/
@[expose] def simAbortWord {n : ℕ} (C : Finset (Fin n)) (s : AuthGMWSimWordState n) :
    ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n) :=
  if C.Nonempty then
    if (pivot? C).isNone then pure s
    else do let _ ← qIdealBack .abort; pure { s with st := s.st.setAbortAll C }
  else pure s

/-- Word-state outer-network handler mirroring `AuthGMWSim.simNet`. -/
@[expose] def simNetWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (s : AuthGMWSimWordState n) :
    ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × AuthGMWSimWordState n) :=
  match q with
  | .initZero i => pure (.ack, simInitZeroWord C i s)
  | .startWire i w op => (fun s' => (.ack, s')) <$> simStartWireWord κ c C i w op s
  | .finishInputShare i w => pure (.ack, if i ∈ C then s else simFinishInputWord κ c i w s)
  | .finishAndShare i w => pure (.ack, if i ∈ C then s else simFinishAndWord κ c i w s)
  | .sacStart i w t =>
    if i ∈ C then pure (.ack, s) else (fun s' => (.ack, s')) <$> simSacStartWord κ c C i w t s
  | .sacFinishProd i w t => pure (.ack, if i ∈ C then s else simSacFinishProdWord κ c i w t s)
  | .sacCommitCoin i w t =>
    if i ∈ C then pure (.ack, s) else (fun s' => (.ack, s')) <$> simSacCommitCoinWord κ c C i w t s
  | .sacOpenCoin i w t =>
    if i ∈ C then pure (.ack, s) else (fun s' => (.ack, s')) <$> simSacOpenCoinWord κ c C i w t s
  | .sacOpenD i w t =>
    if i ∈ C then pure (.ack, s) else (fun s' => (.ack, s')) <$> simSacOpenDWord κ c C i w t s
  | .sacOpenV i w t => pure (.ack, if i ∈ C then s else simSacOpenVWord κ c C i w t s)
  | .sacVerify i w t => pure (.ack, if i ∈ C then s else simSacVerifyWord κ c C i w t s)
  | .syncCommitMask sk => simSyncCommitMaskWord κ c C sk s
  | .syncChallenge sk b => simSyncChallengeWord κ c C sk b s
  | .syncRespond sk b => simSyncRespondWord κ c C sk b s
  | .syncVerify sk => pure (.ack, simSyncVerifyWord κ c C sk s)
  | .finalizeWire w op => (fun s' => (.ack, s')) <$> simFinalizeWireWord κ c C w op s
  | .startOpen i w r => (fun s' => (.ack, s')) <$> simStartOpenWord κ c C i w r s
  | .sendOpen sender w r => (fun s' => (.ack, s')) <$> simSendOpenWord κ c C sender w r s
  | .finalizeOpen w r => (fun s' => (.ack, s')) <$> simFinalizeOpenWord κ c C w r s
  | .abort => (fun s' => (.ack, s')) <$> simAbortWord C s

/-- Word-state simulated subroutine handler mirroring `AuthGMWSim.simSub`. -/
@[expose] def simSubWord {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) :
    (j : Fin (pairCount n + 1)) →
      RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j) →
      AuthGMWSimWordState n →
      ProbOracleComp (IdealNetSpec n) (AuthGMWRealR n × AuthGMWSimWordState n) :=
  Fin.cases
    (fun subQ s =>
      let res := routedPure C MultiHComWordState.stepInput MultiHComWordState.stepBackdoor subQ s.mh
      pure (.inr (.inr ⟨0, res.1⟩), { s with mh := res.2 }))
    (fun e subQ s => do
      let res ← ProbOracleComp.sample (simPairRoutedWord κ C e subQ (s.hm e))
      pure (.inr (.inr ⟨e.succ, res.1⟩), { s with hm := Function.update s.hm e res.2 }))

/-- Single-activation handler of `authGMWSimWord n cap`. -/
@[expose] def handleWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWRealQ n)
    (s : AuthGMWSimWordState n) :
    ProbOracleComp (IdealNetSpec n) (AuthGMWRealR n × AuthGMWSimWordState n) :=
  match q with
  | .inl _ => pure (.inl none, s)
  | .inr (.outer nq) => (fun res => (.inr (.inl res.1), res.2)) <$> simNetWord κ c C nq s
  | .inr (.sub j subQ) => simSubWord κ C j subQ s

end AuthGMWSimWordState

/-- Straight-line word-state dummy-adversary UC simulator matching `authGMWSim n cap` on
`fAuthGMW n cap` and `fAuthGMWWord n cap`. -/
@[expose] def authGMWSimWord (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (AuthGMWRealQ n) (AuthGMWRealR n) := fun κ C => {
  State := AuthGMWSimWordState n
  init := pure (AuthGMWSimWordState.init n κ (cap κ) C)
  handle := AuthGMWSimWordState.handleWord κ (cap κ) C }

/-! ### Checked boundary and codec round-trip witnesses -/

/- Round-trip codec check at `n = 1` (`pairCount 1 = 0`) and `n = 3` (`pairCount 3 = 3`), plus
concrete `simInitZeroWord` behavior. -/
private example :
    let s1 := AuthGMWSimWordState.init 1 0 2 ∅
    let s3 := AuthGMWSimWordState.init 3 1 2 ({2} : Finset (Fin 3))
    let s3' := AuthGMWSimWordState.simInitZeroWord ({2} : Finset (Fin 3)) 0 s3
    let s3Cor := AuthGMWSimWordState.simInitZeroWord ({2} : Finset (Fin 3)) 2 s3
    (authGMWSimWordStateDecoder 1).decode (encAuthGMWSimWordState 1 s1) = s1 ∧
      (authGMWSimWordStateDecoder 3).decode (encAuthGMWSimWordState 3 s3') = s3' ∧
      (s3'.st.party 0).wire.zeroCommitted = true ∧ (s3Cor.st.party 2).wire.zeroCommitted = false :=
  ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, by decide, by decide⟩

end Cslib.Crypto.Protocols.UC

end
