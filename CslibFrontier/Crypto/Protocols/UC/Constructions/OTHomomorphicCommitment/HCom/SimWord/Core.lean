/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimCore

/-!
# Computable Word-State Simulator for `hComProtocol0`

The straight-line simulator `hComSim0 cap` stores total function fields (`ℕ → FixedLenOTState`,
`ℕ → Option Bool`, `Fin (4 * κ) → …`) and samples from affine solution sets with the
`noncomputable` `ProbComp.sampleFinset`, so its state has no binary codec and it cannot carry a
strict-PPT certificate. This module defines the computable counterpart `hComSim0Word cap`, whose
state `HComSimWordState` consists of association lists and bit strings, together with a total
binary codec (#1212).

## Word representation

* **OT sessions.** `SimOTTables` splits the simulated `fotFixedLen` sessions into four prepend-only
  tables, so that updating one field of a session never copies another field. The common message
  width `cap κ + κ` is a parameter of the interpretation and is not stored.
* **Per-session logs.** `openEqs` is one log of constraints tagged by their session index, and
  `delQ` is an association list of delivered outputs.
* **Bit vectors.** `BitString` fields are stored as `List Bool`, and the set `deltaKnown` of sampled
  coordinates as a membership mask.
* **Affine sampling.** Delivered OT outputs are drawn by `sampleGF2Affine`, which self-reduces to
  the GF(2) consistency decider `gf2Consistent` and consumes `cap κ` fair coins.

The abstraction `HComSimWordState.toSimState` is total: it needs no invariant on key uniqueness or
on the lengths of the stored bit strings.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HCom.SimOTTables`, `encSimOTTables`, `simOTTablesDecoder`: table state
  of the simulated OT sessions and its codec.
* `Cslib.Crypto.Protocols.UC.HCom.OpenEqWord`, `DelQWord`: word forms of `OpenEq` and `DelQEntry`.
* `Cslib.Crypto.Protocols.UC.HCom.HComSimWordState`, `encHComSimWordState`,
  `hComSimWordStateDecoder`: word state of the simulator and its codec.
* `Cslib.Crypto.Protocols.UC.HCom.HComSimWordState.toSimState`: interpretation as `HComSimState`.
* `Cslib.Crypto.Protocols.UC.HCom.HComSimWordState.netHandle`,
  `Cslib.Crypto.Protocols.UC.HCom.HComSimWordState.subCorruptVerifier`: outer-network and
  corrupt-verifier OT handlers.
* `Cslib.Crypto.Protocols.UC.hComSim0Word`: the computable word-state simulator.

## Scope and guarantees

All definitions operate inside the two-party, static-corruption, pull-based word-port UC model;
no equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.BitString Cslib.Probability

namespace HCom

/-! ### Simulated OT sessions -/

/-- Four prepend-only tables representing the simulated `fotFixedLen` sessions. -/
structure SimOTTables : Type where
  /-- Width-normalized sender message pairs `(sid, (m₀, m₁))`. -/
  msgs : List (ℕ × (List Bool × List Bool)) := []
  /-- Receiver choice bits `(sid, b)`. -/
  choice : List (ℕ × Bool) := []
  /-- Delivered sessions. -/
  deliv : List ℕ := []
  /-- Aborted sessions. -/
  abort : List ℕ := []
  deriving DecidableEq, Repr

/-- Framed tuple encoding `(msgs, choice, deliv, abort)` and total decoder for `SimOTTables`. -/
dec_structure encSimOTTables simOTTablesDecoder : SimOTTables where
  msgs : (Decoder.list (Decoder.nat.pair (Decoder.bits.pair Decoder.bits))),
  choice : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  deliv : (Decoder.list Decoder.nat),
  abort : (Decoder.list Decoder.nat)

namespace SimOTTables

/-- Interpret the tables at message width `L` as a family of `fotFixedLen` sessions. -/
@[expose] def toSub (L : ℕ) (t : SimOTTables) (sid : ℕ) : FixedLenOTState where
  msgLen := L
  ot :=
    { senderMsgs := (t.msgs.lookup sid).map fun p => ⟨p.1, p.2⟩
      receiverChoice := t.choice.lookup sid
      delivered := t.deliv.contains sid
      aborted := t.abort.contains sid }

/-- Party-port step of session `sid`, mirroring `fotFixedLenInput`. -/
@[expose] def stepInput (L sid : ℕ) (i : Fin 2) (x : OTInput (List Bool)) (t : SimOTTables) :
    Option (OTOutput (List Bool)) × SimOTTables :=
  if i = 0 then
    match x with
    | .send msgs =>
      if (t.msgs.lookup sid).isNone then
        (none, { t with msgs := (sid, listRow L 0 msgs.m₀, listRow L 0 msgs.m₁) :: t.msgs })
      else (none, t)
    | .choose _ | .query => (none, t)
  else
    match x with
    | .choose b =>
      if (t.choice.lookup sid).isNone then (none, { t with choice := (sid, b) :: t.choice })
      else (none, t)
    | .query => ((t.toSub L sid).ot.receiverOutput, t)
    | .send _ => (none, t)

/-- Backdoor step of session `sid`, mirroring `fotFixedLenBackdoor`. -/
@[expose] def stepBackdoor (L sid : ℕ) (q : OTBackdoor) (t : SimOTTables) :
    OTBackdoorReply × SimOTTables :=
  match q with
  | .query => (.status (t.toSub L sid).ot.status, t)
  | .deliver =>
    if (t.msgs.lookup sid).isSome && (t.choice.lookup sid).isSome && !t.abort.contains sid then
      (.ack, { t with deliv := sid :: t.deliv })
    else (.ack, t)
  | .abort =>
    if !t.deliv.contains sid then (.ack, { t with abort := sid :: t.abort }) else (.ack, t)

/-- Routed step of session `sid` under corruption set `C`, mirroring `routedPure`. -/
@[expose] def stepRouted (C : Finset (Fin 2)) (L sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (t : SimOTTables) :
    RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × SimOTTables :=
  match rq with
  | .inl (i, x) =>
    if i ∈ C then
      let p := t.stepInput L sid i x
      (.inl p.1, p.2)
    else (.inl none, t)
  | .inr q =>
    let p := t.stepBackdoor L sid q
    (.inr p.1, p.2)

/-- Fill the sender side of every session `sid < m` that has no message pair with `(d, d)`. -/
@[expose] def fillMsgs (m : ℕ) (d : List Bool) (t : SimOTTables) : SimOTTables :=
  { t with
    msgs := ((List.range m).filter fun sid => (t.msgs.lookup sid).isNone).map
      (fun sid => (sid, (d, d))) ++ t.msgs }

/-- Fill the receiver side of every session `sid < m` that has no choice bit with `false`. -/
@[expose] def fillChoice (m : ℕ) (t : SimOTTables) : SimOTTables :=
  { t with
    choice := ((List.range m).filter fun sid => (t.choice.lookup sid).isNone).map
      (fun sid => (sid, false)) ++ t.choice }

/-- Difference string `M_{j,0} ⊕ M_{j,1}` of session `j`, mirroring `simFullDiff`. -/
@[expose] def fullDiff (L : ℕ) (t : SimOTTables) (j : ℕ) : List Bool :=
  match t.msgs.lookup j with
  | some (m₀, m₁) => listXor L [m₀, m₁]
  | none => List.replicate L false

/-- First `c` bits of the difference string of session `j`, mirroring `simMainDiffs`. -/
@[expose] def mainDiff (c L : ℕ) (t : SimOTTables) (j : ℕ) : List Bool :=
  listRow c 0 (t.fullDiff L j)

/-- Message `M_{j,δ}` of session `j`, mirroring `simSelectOT`. -/
@[expose] def select (t : SimOTTables) (j : ℕ) (δ : Bool) : List Bool :=
  match t.msgs.lookup j with
  | some (m₀, m₁) => if δ then m₁ else m₀
  | none => []

/-- Messages `M_{j,Δ[j]}` of the sessions `j < m`. -/
@[expose] def selectAll (m : ℕ) (t : SimOTTables) (delta : List Bool) : List (List Bool) :=
  (List.range m).map fun j => t.select j (delta.getD j false)

end SimOTTables

/-! ### Simulator state -/

/-- Word form of `OpenEq`: one pre-delivery linear-opening constraint. -/
structure OpenEqWord : Type where
  /-- GF(2) indicator word of the opened slot list. -/
  vec : List Bool
  /-- Ideal XOR value of the opened slots. -/
  idealVal : Bool
  /-- Published tag bit. -/
  tagBit : Bool
  deriving DecidableEq, Repr

/-- Word form of `DelQEntry`: the output of one delivered OT session. -/
structure DelQWord : Type where
  /-- Receiver choice bit. -/
  choice : Bool
  /-- First `cap κ` bits of the output. -/
  main : List Bool
  /-- Last `κ` bits of the output. -/
  mask : List Bool
  deriving DecidableEq, Repr

/-- Framed tuple encoding `(vec, idealVal, tagBit)` and total decoder for `OpenEqWord`. -/
dec_structure encOpenEqWord openEqWordDecoder : OpenEqWord where
  vec : Decoder.bits, idealVal : Decoder.bool, tagBit : Decoder.bool

/-- Framed tuple encoding `(choice, main, mask)` and total decoder for `DelQWord`. -/
dec_structure encDelQWord delQWordDecoder : DelQWord where
  choice : Decoder.bool, main : Decoder.bits, mask : Decoder.bits

/-- Word state of `hComSim0Word`, mirroring `HComSimState`. -/
structure HComSimWordState : Type where
  /-- Simulated dynamic `fotFixedLen` sessions. -/
  sub : SimOTTables := {}
  /-- Whether honest committer `0` setup has started. -/
  committerSetup : Bool := false
  /-- Challenges `es` and response `(ys, tags)` published on `sendSetupResponse`. -/
  setupResp : Option (List (List Bool) × (List Bool × List (List Bool))) := none
  /-- Published masked commit bits `(id, d)`. -/
  sentD : List (ℕ × Bool) := []
  /-- Published opening payloads `(ids, (y, tag))`. -/
  sentOpen : List (List ℕ × (Bool × List Bool)) := []
  /-- Log of pre-delivery opening constraints, tagged by their session. -/
  openEqs : List (ℕ × OpenEqWord) := []
  /-- Delivered OT outputs by session. -/
  delQ : List (ℕ × DelQWord) := []
  /-- Whether honest verifier `1` setup has started. -/
  verifierSetup : Bool := false
  /-- Challenge vectors published on `sendSetupChallenge`. -/
  chalEs : Option (List (List Bool)) := none
  /-- Whether `verifySetup` passed. -/
  setupPassed : Bool := false
  /-- Accepted masked commit bits `(id, d)`. -/
  recvD : List (ℕ × Bool) := []
  /-- Accepted linear openings `(ids, y)`. -/
  recvOpen : List (List ℕ × Bool) := []
  /-- Sticky abort flag. -/
  aborted : Bool := false
  /-- Membership mask of the coordinates of `Δ` already sampled. -/
  deltaKnown : List Bool := []
  /-- Sampled coordinates of `Δ`. -/
  deltaVals : List Bool := []
  /-- Strict-majority difference vector extracted at `sendSetupChallenge`. -/
  extractedU : Option (List Bool) := none
  deriving DecidableEq, Repr

/-- Framed tuple encoding (binary `encNat` slots, framed lists, tagged options) and total decoder
for `HComSimWordState`. -/
dec_structure encHComSimWordState hComSimWordStateDecoder : HComSimWordState where
  sub : simOTTablesDecoder,
  committerSetup : Decoder.bool,
  setupResp : (Decoder.option
    ((Decoder.list Decoder.bits).pair (Decoder.bits.pair (Decoder.list Decoder.bits)))),
  sentD : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  sentOpen : (Decoder.list ((Decoder.list Decoder.nat).pair (Decoder.bool.pair Decoder.bits))),
  openEqs : (Decoder.list (Decoder.nat.pair openEqWordDecoder)),
  delQ : (Decoder.list (Decoder.nat.pair delQWordDecoder)),
  verifierSetup : Decoder.bool,
  chalEs : (Decoder.option (Decoder.list Decoder.bits)),
  setupPassed : Decoder.bool,
  recvD : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  recvOpen : (Decoder.list ((Decoder.list Decoder.nat).pair Decoder.bool)),
  aborted : Decoder.bool,
  deltaKnown : Decoder.bits,
  deltaVals : Decoder.bits,
  extractedU : (Decoder.option Decoder.bits)

/-- Constraints of session `j` in a tagged constraint log, latest first. -/
@[expose] def openEqsAt (l : List (ℕ × OpenEqWord)) (j : ℕ) : List OpenEqWord :=
  (l.filter fun e => e.1 == j).map Prod.snd

/-- Interpret a word constraint as an `OpenEq`. -/
@[expose] def OpenEqWord.toOpenEq (c : ℕ) (e : OpenEqWord) : OpenEq c where
  vec := ofList c e.vec
  idealVal := e.idealVal
  tagBit := e.tagBit

/-- Interpret a word output as a `DelQEntry`. -/
@[expose] def DelQWord.toDelQEntry (c κ : ℕ) (e : DelQWord) : DelQEntry c κ where
  choice := e.choice
  main := ofList c e.main
  mask := ofList κ e.mask

/-- Interpret a word state as a simulator state of `hComSim0`. -/
@[expose] def HComSimWordState.toSimState (c κ : ℕ) (s : HComSimWordState) :
    HComSimState c κ where
  sub := s.sub.toSub (c + κ)
  committerSetup := s.committerSetup
  setupResp := s.setupResp.map fun (es, ys, tags) => (es, ⟨ys, tags⟩)
  sentD id := s.sentD.lookup id
  sentOpen ids := s.sentOpen.lookup ids
  openEqs j := (openEqsAt s.openEqs j.val).map (OpenEqWord.toOpenEq c)
  delQ j := (s.delQ.lookup j.val).map (DelQWord.toDelQEntry c κ)
  verifierSetup := s.verifierSetup
  chalEs := s.chalEs
  setupPassed := s.setupPassed
  recvD id := s.recvD.lookup id
  recvOpen ids := s.recvOpen.lookup ids
  aborted := s.aborted
  deltaKnown := Finset.univ.filter fun j => s.deltaKnown.getD j.val false = true
  deltaVals := ofList (4 * κ) s.deltaVals
  extractedU := s.extractedU.map (ofList c)

/-! ### Word-level vector operations and sampling loops -/

/-- GF(2) indicator word of the slot list `ids`, mirroring `linVec`. -/
@[expose] def linVecWord (c : ℕ) (ids : List ℕ) : List Bool :=
  (List.range c).map fun i => ids.foldl (fun acc id => acc ^^ (id == i)) false

/-- First entry of `ds` that makes up more than half of `ds`, mirroring `strictMajorityVec`. -/
@[expose] def strictMajorityWord (ds : List (List Bool)) : Option (List Bool) :=
  ds.find? fun d => ds.length < 2 * ds.count d

/-- Per-session check-mask bits `T_t[j] ⊕ (e_t ⬝ᵥ main) ⊕ (δ ∧ y_t)` for `t < κ`. -/
@[expose] def maskColumn (c κ : ℕ) (es : List (List Bool)) (ys main : List Bool) (δ : Bool)
    (base : ℕ → Bool) : List Bool :=
  (List.range κ).map fun t =>
    base t ^^ dotMain c (es.getD t []) main ^^ (δ && ys.getD t false)

/-- Setup tag columns `(j, column)` for `j < k`, mirroring `simSetupTagsLoop`. -/
@[expose] def setupTagsLoopWord (c κ : ℕ) (es : List (List Bool)) (ys : List Bool)
    (delQ : List (ℕ × DelQWord)) : ℕ → ProbComp (List (ℕ × List Bool))
  | 0 => pure []
  | k + 1 => do
    let acc ← setupTagsLoopWord c κ es ys delQ k
    match delQ.lookup k with
    | some q =>
      return (k, maskColumn c κ es ys q.main q.choice fun t => q.mask.getD t false) :: acc
    | none =>
      let col ← uniformBits κ
      return (k, col) :: acc

/-- Opening tag bits `(j, bit)` for `j < k` and the extended constraint log, mirroring
`simOpenTagLoop` for the indicator word `a` of the opened slots. -/
@[expose] def openTagLoopWord (c : ℕ) (ids : List ℕ) (a : List Bool) (v : Bool)
    (sentD : List (ℕ × Bool)) (delQ : List (ℕ × DelQWord)) (openEqs : List (ℕ × OpenEqWord)) :
    ℕ → ProbComp (List (ℕ × Bool) × List (ℕ × OpenEqWord))
  | 0 => pure ([], openEqs)
  | k + 1 => do
    let (bits, eqs) ← openTagLoopWord c ids a v sentD delQ openEqs k
    match delQ.lookup k with
    | some q =>
      let bit := dotMain c a q.main ^^
        (q.choice && (v ^^ xorBits (fun id => sentD.lookup id) ids))
      return ((k, bit) :: bits, eqs)
    | none =>
      let eqs0 := (openEqsAt eqs k).map fun e => (e.vec, e.tagBit)
      let h0 := gf2Consistent c ((a, false) :: eqs0)
      let h1 := gf2Consistent c ((a, true) :: eqs0)
      let bit ← if h0 && h1 then unifBool else pure (if h0 then false else true)
      return ((k, bit) :: bits, (k, ⟨a, v, bit⟩) :: eqs)

namespace HComSimWordState

/-- Membership mask of the coordinates of `Δ` that `verifySetup` must fix, mirroring
`simSetupSampleSet`. -/
@[expose] def setupSampleMask (c κ : ℕ) (s : HComSimWordState) (es : List (List Bool))
    (ys : List Bool) : List Bool :=
  (List.range (4 * κ)).map fun j =>
    match s.extractedU with
    | some u =>
      let fd := s.sub.fullDiff (c + κ) j
      !(listRow c 0 fd == listRow c 0 u &&
        (List.range κ).all fun t =>
          ys.getD t false == checkVal c t (es.getD t []) fd)
    | none => true

/-! ### Corrupt-verifier OT sessions -/

/-- GF(2) system satisfied by the first `c` bits of the output of session `sid` at choice bit
`δ`. -/
@[expose] def deliverEqs (c : ℕ) (s : HComSimWordState) (sid : ℕ) (δ : Bool) :
    List (List Bool × Bool) :=
  let dVec := (List.range c).map fun i => (s.sentD.lookup i).getD false
  (openEqsAt s.openEqs sid).map fun e =>
    (e.vec, e.tagBit ^^ (δ && (dotMain c e.vec dVec ^^ e.idealVal)))

/-- Record the delivered output `main ++ mask` of session `sid` at choice bit `δ`. -/
@[expose] def recordDelivery (c κ : ℕ) (s : HComSimWordState) (sid : ℕ) (δ : Bool)
    (main mask : List Bool) : HComSimWordState :=
  let q := listRow c 0 main ++ listRow κ 0 mask
  { s with
    sub := { s.sub with msgs := (sid, (q, q)) :: s.sub.msgs, deliv := sid :: s.sub.deliv }
    delQ := (sid, ⟨δ, main, mask⟩) :: s.delQ }

/-- Check-mask bits of the output of session `sid`: determined by the published setup response, or
uniform before the response. -/
@[expose] def deliverMask (c κ : ℕ) (s : HComSimWordState) (sid : ℕ) (δ : Bool)
    (main : List Bool) : ProbComp (List Bool) :=
  match s.setupResp with
  | some (es, ys, tags) =>
    pure (maskColumn c κ es ys main δ fun t => (tags.getD t []).getD sid false)
  | none => uniformBits κ

/-- Sample and record the output of session `sid` at choice bit `δ`. -/
@[expose] def deliver (c κ : ℕ) (s : HComSimWordState) (sid : ℕ) (δ : Bool) :
    ProbComp HComSimWordState := do
  let main ← sampleGF2Affine c (s.deliverEqs c sid δ)
  let mask ← s.deliverMask c κ sid δ (main.getD [])
  return s.recordDelivery c κ sid δ (main.getD []) mask

/-- Corrupt-verifier handler of session `sid`, mirroring `simSubCorruptVerifier`. -/
@[expose] def subCorruptVerifier (c κ sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (s : HComSimWordState) :
    ProbComp (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × HComSimWordState) :=
  match rq with
  | .inl (i, x) =>
    if i = 1 then
      let p := s.sub.stepInput (c + κ) sid 1 x
      pure (.inl p.1, { s with sub := p.2 })
    else pure (.inl none, s)
  | .inr .query => pure (.inr (.status (s.sub.toSub (c + κ) sid).ot.status), s)
  | .inr .abort =>
    let p := s.sub.stepBackdoor (c + κ) sid .abort
    pure (.inr p.1, { s with sub := p.2 })
  | .inr .deliver =>
    if sid < 4 * κ && s.committerSetup && !s.sub.deliv.contains sid &&
        !s.sub.abort.contains sid then
      match s.sub.choice.lookup sid with
      | some δ => (fun s' => (.inr .ack, s')) <$> s.deliver c κ sid δ
      | none => pure (.inr .ack, s)
    else pure (.inr .ack, s)

/-! ### Outer-network handlers -/

/-- Handler of `startCommitterSetup`. -/
@[expose] def netStartCommitterSetup (c κ : ℕ) (C : Finset (Fin 2)) (s : HComSimWordState) :
    HComNetR × HComSimWordState :=
  if (0 : Fin 2) ∈ C || s.committerSetup then (.ack, s)
  else (.ack, { s with
    committerSetup := true
    sub := s.sub.fillMsgs (4 * κ) (List.replicate (c + κ) false) })

/-- Handler of `startVerifierSetup`. -/
@[expose] def netStartVerifierSetup (κ : ℕ) (C : Finset (Fin 2)) (s : HComSimWordState) :
    HComNetR × HComSimWordState :=
  if (1 : Fin 2) ∈ C || s.verifierSetup then (.ack, s)
  else (.ack, { s with verifierSetup := true, sub := s.sub.fillChoice (4 * κ) })

/-- Handler of `sendSetupChallenge`. -/
@[expose] def netSendSetupChallenge (c κ : ℕ) (C : Finset (Fin 2)) (s : HComSimWordState) :
    ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState) :=
  if (1 : Fin 2) ∈ C then pure (.challenge none, s)
  else match s.chalEs with
    | some es => pure (.challenge (some es), s)
    | none =>
      if s.aborted || !s.verifierSetup then pure (.challenge none, s)
      else match pollFixedLenSubState (s.sub.toSub (c + κ)) (4 * κ) with
        | .aborted => do
          let _ ← qIdeal (.inr .abort)
          return (.challenge none, { s with aborted := true })
        | .pending => pure (.challenge none, s)
        | .ready _ => do
          let es ← ProbOracleComp.sample (OracleComp.replicate κ (uniformBits c))
          return (.challenge (some es), { s with
            chalEs := some es
            extractedU :=
              if (0 : Fin 2) ∈ C then
                strictMajorityWord ((List.range (4 * κ)).map (s.sub.mainDiff c (c + κ)))
              else none })

/-- Handler of `sendSetupResponse`. -/
@[expose] def netSendSetupResponse (c κ : ℕ) (C : Finset (Fin 2)) (es : List (List Bool))
    (s : HComSimWordState) : ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState) :=
  if (0 : Fin 2) ∈ C then pure (.setupResp none, s)
  else match s.setupResp with
    | some (_, ys, tags) => pure (.setupResp (some ⟨ys, tags⟩), s)
    | none =>
      let authOk := if (1 : Fin 2) ∈ C then true else s.chalEs == some es
      if s.committerSetup && authOk && es.length == κ then do
        let ys ← ProbOracleComp.sample (uniformBits κ)
        let cols ← ProbOracleComp.sample (setupTagsLoopWord c κ es ys s.delQ (4 * κ))
        let tags := (List.range κ).map fun t =>
          (List.range (4 * κ)).map fun j => ((cols.lookup j).getD []).getD t false
        return (.setupResp (some ⟨ys, tags⟩), { s with setupResp := some (es, (ys, tags)) })
      else pure (.setupResp none, s)

/-- Handler of `verifySetup`. -/
@[expose] def netVerifySetup (c κ : ℕ) (C : Finset (Fin 2)) (resp : SetupResp)
    (s : HComSimWordState) : ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState) :=
  if (1 : Fin 2) ∈ C || s.aborted || s.setupPassed || !s.verifierSetup then pure (.ack, s)
  else match s.chalEs with
    | none => pure (.ack, s)
    | some es =>
      if (0 : Fin 2) ∈ C then do
        let known := s.setupSampleMask c κ es resp.ys
        let w ← ProbOracleComp.sample (uniformBits (4 * κ))
        let delta := (List.range (4 * κ)).map fun j =>
          if known.getD j false then w.getD j false else false
        if checkSetupResp c κ delta (s.sub.selectAll (4 * κ) delta) es resp then
          return (.ack, { s with setupPassed := true, deltaKnown := known, deltaVals := delta })
        else do
          let _ ← qIdeal (.inr .abort)
          return (.ack, { s with aborted := true, deltaKnown := known, deltaVals := delta })
      else if s.setupResp.map Prod.snd == some (resp.ys, resp.tags) then
        pure (.ack, { s with setupPassed := true })
      else pure (.ack, s)

/-- Handler of `sendCommit`. -/
@[expose] def netSendCommit (C : Finset (Fin 2)) (id : ℕ) (s : HComSimWordState) :
    ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState) :=
  if (0 : Fin 2) ∈ C then pure (.commitBit none, s)
  else match s.sentD.lookup id with
    | some d => pure (.commitBit (some d), s)
    | none =>
      if !s.committerSetup then pure (.commitBit none, s)
      else do
        match ← qIdeal (.inr (.queryCommit id)) with
        | .inr (some (.committed _)) =>
          let d ← ProbOracleComp.sample unifBool
          return (.commitBit (some d), { s with sentD := (id, d) :: s.sentD })
        | _ => return (.commitBit none, s)

/-- Handler of `recvCommit`. -/
@[expose] def netRecvCommit (c : ℕ) (C : Finset (Fin 2)) (id : ℕ) (d : Bool)
    (s : HComSimWordState) : ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState) :=
  if (1 : Fin 2) ∈ C || s.aborted || !s.setupPassed || !(id < c) ||
      (s.recvD.lookup id).isSome then pure (.ack, s)
  else if (0 : Fin 2) ∈ C then do
    let _ ← qIdeal (.inl (0, .commit id (d ^^ (s.extractedU.getD []).getD id false)))
    let _ ← qIdeal (.inr (.deliverCommit id))
    return (.ack, { s with recvD := (id, d) :: s.recvD })
  else if s.sentD.lookup id == some d then do
    let _ ← qIdeal (.inr (.deliverCommit id))
    return (.ack, { s with recvD := (id, d) :: s.recvD })
  else pure (.ack, s)

/-- Handler of `sendOpen`. -/
@[expose] def netSendOpen (c κ : ℕ) (C : Finset (Fin 2)) (ids : List ℕ) (s : HComSimWordState) :
    ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState) :=
  if (0 : Fin 2) ∈ C then pure (.openMsg none, s)
  else match s.sentOpen.lookup ids with
    | some msg => pure (.openMsg (some msg), s)
    | none =>
      if !s.committerSetup || !ids.all (fun id => (s.sentD.lookup id).isSome) then
        pure (.openMsg none, s)
      else do
        match ← qIdeal (.inr (.queryOpen ids)) with
        | .inr (some (.openedLin _ v)) =>
          let (bits, eqs) ← ProbOracleComp.sample
            (openTagLoopWord c ids (linVecWord c ids) v s.sentD s.delQ s.openEqs (4 * κ))
          let tag := (List.range (4 * κ)).map fun j => (bits.lookup j).getD false
          return (.openMsg (some (v, tag)), { s with
            sentOpen := (ids, (v, tag)) :: s.sentOpen
            openEqs := eqs })
        | _ => return (.openMsg none, s)

/-- Accept or reject the opening `(y, tag)` of `ids` against the choice vector `delta`; `s'` is the
state carrying the updated knowledge of `Δ`. -/
@[expose] def settleOpen (κ : ℕ) (ids : List ℕ) (y : Bool) (tag delta : List Bool)
    (s' : HComSimWordState) : ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState) :=
  if checkOpenMsg κ delta (s'.sub.selectAll (4 * κ) delta) (fun id => s'.recvD.lookup id)
      ids y tag then do
    let _ ← qIdeal (.inl (0, .openLin ids))
    let _ ← qIdeal (.inr (.deliverOpen ids))
    return (.ack, { s' with recvOpen := (ids, y) :: s'.recvOpen })
  else do
    let _ ← qIdeal (.inr .abort)
    return (.ack, { s' with aborted := true })

/-- Handler of `recvOpen`. -/
@[expose] def netRecvOpen (c κ : ℕ) (C : Finset (Fin 2)) (ids : List ℕ) (y : Bool)
    (tag : List Bool) (s : HComSimWordState) :
    ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState) :=
  if (1 : Fin 2) ∈ C || s.aborted || !s.setupPassed || (s.recvOpen.lookup ids).isSome ||
      !ids.all (fun id => (s.recvD.lookup id).isSome) then pure (.ack, s)
  else if (0 : Fin 2) ∈ C then
    if y == (xorBits (fun id => s.recvD.lookup id) ids ^^
        dotMain c (linVecWord c ids) (s.extractedU.getD [])) then
      s.settleOpen κ ids y tag ((List.range (4 * κ)).map fun j => s.deltaVals.getD j false)
    else do
      let w ← ProbOracleComp.sample (uniformBits (4 * κ))
      let delta := (List.range (4 * κ)).map fun j =>
        if s.deltaKnown.getD j false then s.deltaVals.getD j false else w.getD j false
      { s with deltaKnown := List.replicate (4 * κ) true, deltaVals := delta }.settleOpen
        κ ids y tag delta
  else if s.sentOpen.lookup ids == some (y, tag) then do
    let _ ← qIdeal (.inr (.deliverOpen ids))
    return (.ack, { s with recvOpen := (ids, y) :: s.recvOpen })
  else pure (.ack, s)

/-- Outer-network handler of `hComSim0Word cap`, mirroring `simOuter`. -/
@[expose] def netHandle (c κ : ℕ) (C : Finset (Fin 2)) (nq : HComNetQ) (s : HComSimWordState) :
    ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState) :=
  match nq with
  | .startCommitterSetup => pure (s.netStartCommitterSetup c κ C)
  | .startVerifierSetup => pure (s.netStartVerifierSetup κ C)
  | .sendSetupChallenge => s.netSendSetupChallenge c κ C
  | .sendSetupResponse es => s.netSendSetupResponse c κ C es
  | .verifySetup resp => s.netVerifySetup c κ C resp
  | .sendCommit id => s.netSendCommit C id
  | .recvCommit id d => s.netRecvCommit c C id d
  | .sendOpen ids => s.netSendOpen c κ C ids
  | .recvOpen ids y tag => s.netRecvOpen c κ C ids y tag

end HComSimWordState

end HCom

open HCom

/-- Computable word-state counterpart of the straight-line simulator `hComSim0 cap`. -/
@[expose] def hComSim0Word (cap : ℕ → ℕ) : HComSim := fun κ C =>
  { State := HComSimWordState
    init := pure {}
    handle q s := match q with
      | .inl _ => pure (.inl none, s)
      | .inr (.outer nq) => (fun p => (.inr (.inl p.1), p.2)) <$> s.netHandle (cap κ) κ C nq
      | .inr (.sub sid rq) =>
        if (0 : Fin 2) ∉ C && (1 : Fin 2) ∈ C then
          (fun p => (.inr (.inr p.1), p.2)) <$>
            ProbOracleComp.sample (s.subCorruptVerifier (cap κ) κ sid rq)
        else
          let p := s.sub.stepRouted C (cap κ + κ) sid rq
          pure (.inr (.inr p.1), { s with sub := p.2 }) }

end Cslib.Crypto.Protocols.UC

end
