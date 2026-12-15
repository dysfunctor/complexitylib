/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedOldFactors
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedOldFactors
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketIterationClock
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketPreparedClock
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock

/-! # The fixed conjunction machine for original butterfly factors -/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors

open Turing Turing.MultiTapeTM Universal

/-- A false tag runs the original bucket verifier and a true tag runs the relay verifier. -/
abbrev TaggedRequest := Bool × List Bool

/-- The batch carries one public simulation clock and requests in owner order. -/
@[expose] def batchEncoding : (ℕ × List TaggedRequest) ↪ List Bool :=
  encProd encUnary (encList (encProd encBool encBits))

/-- An original factor accepts exactly when its native output is the encoding of one. -/
def requestAccepts (bucket relay : Desc) (clock : ℕ) (request : TaggedRequest) : Bool :=
  decide (runWord (if request.1 then relay else bucket) request.2 clock = some (encNat 1))

/-- Run the same clocked dispatcher on each requested original factor and conjoin its results. -/
def batchAccepts (bucket relay : Desc) (batch : ℕ × List TaggedRequest) : Bool :=
  batch.2.all (requestAccepts bucket relay batch.1)

private theorem computableInPolyTime_requestAccepts (bucket relay : Desc) :
    ComputableInPolyTime (fun p : ℕ × TaggedRequest => requestAccepts bucket relay p.1 p.2)
      (encProd encUnary (encProd encBool encBits)) encBool := by
  let tag := encProd encBool encBits
  have hrequest := ComputableInPolyTime.snd encUnary tag
  have hclock := ComputableInPolyTime.fst encUnary tag
  have hdesc : ComputableInPolyTime
      (fun p : ℕ × TaggedRequest => if p.2.1 then relay else bucket) _ eDesc :=
    ComputableInPolyTime.ite hrequest.fst' (ComputableInPolyTime.const relay)
      (ComputableInPolyTime.const bucket)
  exact (computableInPolyTime_runWord hdesc hrequest.snd' hclock).decide_eq'
    (ComputableInPolyTime.const (some (encNat 1)))

private theorem computableInPolyTime_batchAccepts (bucket relay : Desc) :
    ComputableInPolyTime (batchAccepts bucket relay) batchEncoding encBool :=
  ComputableInPolyTime.allWith (computableInPolyTime_requestAccepts bucket relay)
    (ComputableInPolyTime.fst ..) (ComputableInPolyTime.snd ..)

/-- A single fixed machine runs every batch. Its clock and workspace depend on the
public bound on the input length. -/
theorem exists_batchMachine (bucket relay : Desc) :
    ∃ (c d tapes : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM tapes Bool Q),
      ∀ (batch : ℕ × List TaggedRequest) limit, (batchEncoding batch).length ≤ limit →
        tm.ComputesInTimeAndSpace (batchEncoding batch) (encBool (batchAccepts bucket relay batch))
          (c * (limit + 1) ^ d) (c * (limit + 1) ^ d) := by
  obtain ⟨time, space, htime, hspace, tapes, Q, finite, tm, computes⟩ :=
    computableInPolyTime_batchAccepts bucket relay
  obtain ⟨c, d, hbound⟩ := Cslib.Circuits.Arithmetic.exists_timeSpace_bound htime hspace
  refine ⟨c, d, tapes, Q, finite, tm, fun batch limit bound => ?_⟩
  obtain ⟨out, ticks, room⟩ := computes batch
  obtain ⟨ht, hs⟩ := hbound bound
  exact ⟨out, ticks.mono ht, room.mono hs⟩

/-- The framed requests and one unary timeout fit a bound in public batch dimensions. -/
theorem batchEncoding_length_le (clock owners cap : ℕ) (requests : List TaggedRequest)
    (count : requests.length ≤ owners) (bound : ∀ p ∈ requests, p.2.length ≤ cap) :
    (batchEncoding (clock, requests)).length ≤ 2 * clock + 1 + owners * (2 * cap + 7) := by
  unfold batchEncoding
  rw [length_encProd]
  apply Nat.add_le_add
  · change 2 * (List.replicate clock true).length + 1 ≤ 2 * clock + 1
    simp
  · apply (length_encList_le _ _ (b := cap + 3) ?_).trans
    · exact Nat.mul_le_mul count (by omega)
    · intro p hp
      have h := bound p hp
      simp only [length_encProd, encBool_apply, List.length_singleton, encBits_apply]
      omega

/-- The dispatcher compares the result of the actual halted original machine. -/
theorem requestAccepts_eq {tapes : ℕ} {Q : Type} [Fintype Q] (e : Q ↪ ℕ)
    (tm : MultiTapeTM tapes Bool Q) (bucket relay : Desc) (clock : ℕ) (request : TaggedRequest)
    (tag : (if request.1 then relay else bucket) = desc e eBit tm)
    (halt : (tm.runFrom (tm.initCfg request.2) clock).Halted) :
    requestAccepts bucket relay clock request =
      decide ((tm.runFrom (tm.initCfg request.2) clock).output = encNat 1) := by
  unfold requestAccepts
  rw [tag, runWord_desc_of_halted e tm halt (le_refl _)]
  simp only [Option.some.injEq]

section Prepared

open WordRAM WordRAM.RegisterTrace WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.NativeWeightedBucket
open Butterfly.Chronological.Fetch SixPartyLayout.NativeMotifInput ShrinkVertexStep
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program BorderBucketBounds)
open SixPartyLayout.NativeMotifInput.TerminalRecordGather

variable {h d low t k w : ℕ} {K W E : Type} [Field K]
  (hh : 2 ≤ h) (hd : 2 ≤ d)
  (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
  (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
  (cover : advice.length + t ≤ 2 ^ (h + low))
  (start : RowAdjacency.Row 115 k)
  {src dst : E → W} {M : WidthNetwork src dst K}
  {place : NumberedPosition h h → W} {records : RecordFamily W}

local notation "P" => Memory.ordinary program
local notation "pre" => Clock.literals h low t advice
local notation "cap" => Clock.length_literals advice cover
local notation "haltOne" => (fun a => (BucketTerminal.haltOne a : K))
local notation "N" => paddedButterflyPhysicalNetwork hh hd pre cap cmp control alu P start haltOne

variable (eval : PreparedContraction (paddedButterflyPhysicalNetwork hh hd
    (Clock.literals h low t advice) (Clock.length_literals advice cover) cmp control alu
    (Memory.ordinary program) start (fun a => (BucketTerminal.haltOne a : K)))
    M place records.Address)
  (ports : OriginalPortRecords eval) (v : W) (hidden : eval.Hidden v)
  (edgeBits : (e : E) → BitString (M.width e))
  {count : ℕ} (order : records.Address v ≃ Fin count)

local notation "Layout" => eval.sourceLayout v hidden edgeBits order
local notation "Packed" => FieldTape.pack Layout (eval.sourceWords v hidden edgeBits order)
local notation "OldBits" =>
  (fun (u : {u // place u = v}) =>
    readPaddedButterflyBits (h := h) (low := low) (r := 115) (k := k) (w := w)
      hd (eval.oldAssignment v hidden edgeBits u))

/-- The exact dispatcher request uses either the bucket frame on the retained tape or the
relay frame on its four checked old-port cuts. -/
def RequestOn (u : {u // place u = v}) (base : ℕ) (mem : ℕ → ℕ) (privateWidth : ℕ)
    (request : TaggedRequest) : Prop :=
  (∃ (ticks : ℕ) (frame : RawFrame × List Bool), u.val.1.val = 0 ∧
    frame.2 = List.ofFn (readTape Layout base mem) ∧
    request = (false, requestEncoding (2 * w + 16, ticks, frame))) ∨
  (∃ cut : Fin 4 → SixPartyLayout.NativeMotifInput.Slice (Layout).extent
      (inputPortSize h low 115 k w), u.val.1.val ≠ 0 ∧
    (∀ j b, (cut j).read (readTape Layout base mem) b =
      OldBits u (packetArc (oldPosition v u) j) (portIndex.symm b)) ∧
    request = (true, RelayScan.requestEncoding
      (privateWidth, 55 * inputPortSize h low 115 k w + 58,
        relayWords (oldPosition v u) (fun j => (cut j).read (readTape Layout base mem)))))

/-- The requests chosen by the retained tape proof feed one fixed deterministic dispatcher.
The aggregate is the product of the original factors in the selected owner fiber. -/
theorem orderedOldFactors_batch {owners bucketTapes relayTapes : ℕ} {BQ RQ : Type}
    [Fintype BQ] [Fintype RQ] (eBucket : BQ ↪ ℕ) (eRelay : RQ ↪ ℕ)
    (bucketMachine : MultiTapeTM bucketTapes Bool BQ)
    (relayMachine : MultiTapeTM relayTapes Bool RQ)
    {bucketThreshold relayThreshold n R recordCap fieldGain privateWidth : ℕ}
    (bucket : VerifiesPreparedBucket (K := K) hh hd cmp control alu P advice cover start
      bucketThreshold bucketMachine eval ports)
    (relay : VerifiesOldRelay relayThreshold relayMachine)
    (profile : BorderBucketBounds n R h low t k w recordCap fieldGain)
    (bucketReady : bucketThreshold ≤ n) (relayReady : relayThreshold ≤ n)
    (bounded : eval.BoundsFieldWidths fieldGain) (hCount : count ≤ recordCap)
    (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
    (ownerOrder : {u // place u = v} ≃ Fin owners) (base : ℕ) (mem : ℕ → ℕ)
    (gathered : readTape Layout base mem = Packed)
    (ready : ∀ u : {u // place u = v}, u.val.1.val ≠ 0 →
      ∀ fields : Fin 4 → BitString (inputPortSize h low 115 k w),
        (∀ i j, fields i j = OldBits u (packetArc (oldPosition v u) i) (portIndex.symm j)) →
        RelayBudget n privateWidth h low k w (relayWords (oldPosition v u) fields)) :
    ∃ request : Fin owners → TaggedRequest,
      (∀ i, RequestOn hh hd cmp control alu advice cover start eval v hidden edgeBits order
        (ownerOrder.symm i) base mem privateWidth (request i)) ∧
      let input := (n ^ 20, List.ofFn request)
      let accept := batchAccepts (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine)
        input
      letI := Fintype.ofFinite {u // place u = v}
      (∏ u : {u // place u = v}, (N).tensor u.val (eval.oldAssignment v hidden edgeBits u)) =
        if accept then 1 else 0 := by
  classical
  obtain ⟨output, runs, product⟩ := orderedOldFactors_run hh hd cmp control alu advice cover start
    eval ports v hidden edgeBits order bucketMachine relayMachine bucket relay profile bucketReady
    relayReady bounded hCount dense ownerOrder base mem gathered ready
  let bucketDesc := desc eBucket eBit bucketMachine
  let relayDesc := desc eRelay eBit relayMachine
  have requests (i : Fin owners) : ∃ request : TaggedRequest,
      RequestOn hh hd cmp control alu advice cover start eval v hidden edgeBits order
        (ownerOrder.symm i) base mem privateWidth request ∧
      requestAccepts bucketDesc relayDesc (n ^ 20) request = decide (output i = encNat 1) := by
    rcases runs i with ⟨ticks, frame, zero, tape, halt, result⟩ |
      ⟨cut, nonzero, read, halt, result⟩
    · let request : TaggedRequest := (false, requestEncoding (2 * w + 16, ticks, frame))
      refine ⟨request, Or.inl ⟨ticks, frame, zero, tape, rfl⟩, ?_⟩
      rw [requestAccepts_eq eBucket bucketMachine bucketDesc relayDesc _ request rfl halt, result]
    · let words := relayWords (oldPosition v (ownerOrder.symm i))
        (fun j => (cut j).read (readTape Layout base mem))
      let request : TaggedRequest :=
        (true, RelayScan.requestEncoding
          (privateWidth, 55 * inputPortSize h low 115 k w + 58, words))
      refine ⟨request, Or.inr ⟨cut, nonzero, read, rfl⟩, ?_⟩
      rw [requestAccepts_eq eRelay relayMachine bucketDesc relayDesc _ request rfl halt, result]
  choose request image exactRequest using requests
  refine ⟨request, image, ?_⟩
  have accept : batchAccepts bucketDesc relayDesc (n ^ 20, List.ofFn request) =
      (List.ofFn fun i => decide (output i = encNat 1)).all id := by
    calc
      _ = ((List.ofFn request).map (requestAccepts bucketDesc relayDesc (n ^ 20))).all id := by
        simp only [batchAccepts, List.all_map, Function.comp_def, id_eq]
      _ = _ := by simp only [List.map_ofFn, Function.comp_def, exactRequest]
  simpa only [accept, bucketDesc, relayDesc] using product

/-- The four canonical cuts into the packed source layout at an original owner. -/
noncomputable def retainedPortCuts (u : {u // place u = v}) :
    Fin 4 → SixPartyLayout.NativeMotifInput.Slice (Layout).extent (inputPortSize h low 115 k w) :=
  let slots := butterflyPortSlot hd
  let key (i : Fin 4) := ports.key v u (bucketHalfSlot slots slots i)
  let read := ports.paddedBucketRead hh hd pre cap cmp control alu P start haltOne
    v hidden edgeBits u
  eval.bucketCuts v hidden edgeBits order (oldPosition v u) (OldBits u) key read

/-- The old relay arguments are read from the exact same canonical cuts as the bucket frame. -/
theorem retainedPortCuts_read (u : {u // place u = v}) (base : ℕ) (mem : ℕ → ℕ)
    (gathered : readTape Layout base mem = Packed) :
    ∀ i j, (retainedPortCuts hh hd cmp control alu advice cover start eval ports
      v hidden edgeBits order u i).read (readTape Layout base mem) j =
      OldBits u (packetArc (oldPosition v u) i) (portIndex.symm j) := by
  rw [gathered]
  apply eval.bucketCuts_read
  exact ports.paddedBucketRead hh hd pre cap cmp control alu P start haltOne
    v hidden edgeBits u

/-- The actual cursor-zero bucket frame on the shared retained memory. -/
noncomputable def retainedBucketInput (u : {u // place u = v}) (base : ℕ) (mem : ℕ → ℕ) :
    List Bool :=
  let bucket := oldPosition v u
  let slice := Clock.bucketAdvice h low t advice bucket.2
  let fixedAt := inputFixed h low 115 k w
  let tape := inputClip h low 115 k w
  let dispatch := ProgramTape.backend (instructionArea h low 115 k w slice.length (P).length)
  let zero q : Data q := ⟨fun _ => 0, fun _ => 0⟩
  let head := (initialWith dispatch bucket low t 115 k inputBase fixedAt tape advice
    (fun _ => 0) (zero 267) (zero 544) (zero 238) (zero 89)).regs
  let cut := retainedPortCuts hh hd cmp control alu advice cover start eval ports
    v hidden edgeBits order u
  let frame := (historyRawFrame h low head start slice P cut, List.ofFn (readTape Layout base mem))
  let ticks := 3878 + serializedTicks bucket low t 115 k w advice.length
  requestEncoding (2 * w + 16, ticks, frame)

/-- The exact request at an original owner, with the tag determined by its old cursor. -/
noncomputable def retainedRequest (u : {u // place u = v}) (base : ℕ) (mem : ℕ → ℕ)
    (privateWidth : ℕ) : TaggedRequest :=
  if u.val.1.val = 0 then
    (false, retainedBucketInput hh hd cmp control alu advice cover start eval ports
      v hidden edgeBits order u base mem)
  else
    let cut := retainedPortCuts hh hd cmp control alu advice cover start eval ports
      v hidden edgeBits order u
    let words := relayWords (oldPosition v u) (fun j => (cut j).read (readTape Layout base mem))
    (true, RelayScan.requestEncoding
      (privateWidth, 55 * inputPortSize h low 115 k w + 58, words))

/-- The exact cursor-selected request has a completed native run and the correct factor verdict. -/
theorem retainedRequest_accepts {bucketTapes relayTapes : ℕ} {BQ RQ : Type}
    [Fintype BQ] [Fintype RQ] (eBucket : BQ ↪ ℕ) (eRelay : RQ ↪ ℕ)
    (bucketMachine : MultiTapeTM bucketTapes Bool BQ)
    (relayMachine : MultiTapeTM relayTapes Bool RQ)
    {bucketThreshold relayThreshold n R recordCap fieldGain privateWidth : ℕ}
    (bucket : VerifiesPreparedBucket (K := K) hh hd cmp control alu P advice cover start
      bucketThreshold bucketMachine eval ports)
    (relay : VerifiesOldRelay relayThreshold relayMachine)
    (profile : BorderBucketBounds n R h low t k w recordCap fieldGain)
    (bucketReady : bucketThreshold ≤ n) (relayReady : relayThreshold ≤ n)
    (bounded : eval.BoundsFieldWidths fieldGain) (hCount : count ≤ recordCap)
    (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
    (u : {u // place u = v}) (base : ℕ) (mem : ℕ → ℕ) (gathered : readTape Layout base mem = Packed)
    (ready : u.val.1.val ≠ 0 → ∀ fields : Fin 4 → BitString (inputPortSize h low 115 k w),
      (∀ i j, fields i j = OldBits u (packetArc (oldPosition v u) i) (portIndex.symm j)) →
      RelayBudget n privateWidth h low k w (relayWords (oldPosition v u) fields)) :
    requestAccepts (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine) (n ^ 20)
      (retainedRequest hh hd cmp control alu advice cover start eval ports
        v hidden edgeBits order u base mem privateWidth) = true ↔
      (N).tensor u.val (eval.oldAssignment v hidden edgeBits u) = 1 := by
  by_cases cursor : u.val.1.val = 0
  · obtain ⟨_, value, bit, halt, output, sound⟩ :=
      VerifiesPreparedBucket.run_of_border_bounds hh hd cmp control alu advice cover start
        bucket profile bucketReady bounded v hidden edgeBits u order hCount cursor dense
    let input := retainedBucketInput hh hd cmp control alu advice cover start eval ports
      v hidden edgeBits order u base mem
    let z := bucketMachine.runFrom (bucketMachine.initCfg input) (n ^ 20)
    have halted : z.Halted := by
      unfold z input retainedBucketInput
      rw [gathered]
      exact halt
    have result : z.output = encNat value := by
      unfold z input retainedBucketInput
      rw [gathered]
      exact output
    rw [retainedRequest, ite_eq_left cursor]
    change requestAccepts (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine)
      (n ^ 20) (false, input) = true ↔ _
    rw [requestAccepts_eq eBucket bucketMachine (desc eBucket eBit bucketMachine)
      (desc eRelay eBit relayMachine) _ (false, input) rfl halted, decide_eq_true_eq,
      show (bucketMachine.runFrom (bucketMachine.initCfg input) (n ^ 20)).output = _ from result,
      encNat.injective.eq_iff, ← sound]
    have binary : value = 0 ∨ value = 1 := by omega
    rcases binary with rfl | rfl <;> simp
  · let cut := retainedPortCuts hh hd cmp control alu advice cover start eval ports
      v hidden edgeBits order u
    let fields (i : Fin 4) := (cut i).read (readTape Layout base mem)
    let words := relayWords (oldPosition v u) fields
    let ticks := 55 * inputPortSize h low 115 k w + 58
    let input := RelayScan.requestEncoding (privateWidth, ticks, words)
    have reads := retainedPortCuts_read hh hd cmp control alu advice cover start eval ports
      v hidden edgeBits order u base mem gathered
    have fit := ready cursor fields reads
    have oldCursor : (oldPosition v u).1.val ≠ 0 := cursor
    unfold VerifiesOldRelay at relay
    obtain ⟨halted, exactVerdict⟩ := relay (K := K) n pre cap cmp control alu P start
      (oldPosition v u) oldCursor (OldBits u) fields reads relayReady fit.room fit.input fit.cells
      fit.ticks fit.width fit.encoded
    rw [retainedRequest, ite_eq_right cursor]
    change requestAccepts (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine)
      (n ^ 20) (true, input) = true ↔ _
    rw [requestAccepts_eq eRelay relayMachine (desc eBucket eBit bucketMachine)
      (desc eRelay eBit relayMachine) _ (true, input) rfl halted, decide_eq_true_eq]
    have pos : numberedButterflyPosition h (oldPosition v u) = u.val :=
      Equiv.apply_symm_apply _ _
    rw [← paddedButterflyPhysicalNetwork_tensor hh hd pre cap cmp control alu P start haltOne
      (oldPosition v u) (eval.oldAssignment v hidden edgeBits u), pos] at exactVerdict
    exact exactVerdict

/-- Encode the dispatcher input in the exact retained owner order with a common public clock. -/
noncomputable def retainedBatch {owners : ℕ} (ownerOrder : {u // place u = v} ≃ Fin owners)
    (n privateWidth base : ℕ) (mem : ℕ → ℕ) : ℕ × List TaggedRequest :=
  (n ^ 20, List.ofFn fun i => retainedRequest hh hd cmp control alu advice cover start eval ports
    v hidden edgeBits order (ownerOrder.symm i) base mem privateWidth)

/-- A bound on the individual request widths gives the same public clock for every batch
of the specified owner count, including different retained candidate values. -/
theorem retainedBatch_encoding_length_le {owners : ℕ}
    (ownerOrder : {u // place u = v} ≃ Fin owners)
    (n privateWidth base : ℕ) (mem : ℕ → ℕ) (requestCap : ℕ)
    (room : ∀ u, (retainedRequest hh hd cmp control alu advice cover start eval ports
      v hidden edgeBits order u base mem privateWidth).2.length ≤ requestCap) :
    (batchEncoding (retainedBatch hh hd cmp control alu advice cover start eval ports
      v hidden edgeBits order ownerOrder n privateWidth base mem)).length ≤
      2 * n ^ 20 + 1 + owners * (2 * requestCap + 7) := by
  unfold retainedBatch
  apply batchEncoding_length_le
  · exact List.length_ofFn.le
  · intro request member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact room (ownerOrder.symm i)

/-- The deterministic dispatcher on the exact retained request table accepts just when all
original factors are one. -/
theorem retainedBatch_accepts {owners bucketTapes relayTapes : ℕ} {BQ RQ : Type}
    [Fintype BQ] [Fintype RQ] (eBucket : BQ ↪ ℕ) (eRelay : RQ ↪ ℕ)
    (bucketMachine : MultiTapeTM bucketTapes Bool BQ)
    (relayMachine : MultiTapeTM relayTapes Bool RQ)
    {bucketThreshold relayThreshold n R recordCap fieldGain privateWidth : ℕ}
    (bucket : VerifiesPreparedBucket (K := K) hh hd cmp control alu P advice cover start
      bucketThreshold bucketMachine eval ports)
    (relay : VerifiesOldRelay relayThreshold relayMachine)
    (profile : BorderBucketBounds n R h low t k w recordCap fieldGain)
    (bucketReady : bucketThreshold ≤ n) (relayReady : relayThreshold ≤ n)
    (bounded : eval.BoundsFieldWidths fieldGain) (hCount : count ≤ recordCap)
    (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
    (ownerOrder : {u // place u = v} ≃ Fin owners) (base : ℕ) (mem : ℕ → ℕ)
    (gathered : readTape Layout base mem = Packed)
    (ready : ∀ u : {u // place u = v}, u.val.1.val ≠ 0 →
      ∀ fields : Fin 4 → BitString (inputPortSize h low 115 k w),
        (∀ i j, fields i j = OldBits u (packetArc (oldPosition v u) i) (portIndex.symm j)) →
        RelayBudget n privateWidth h low k w (relayWords (oldPosition v u) fields)) :
    let input := retainedBatch hh hd cmp control alu advice cover start eval ports
      v hidden edgeBits order ownerOrder n privateWidth base mem
    batchAccepts (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine) input = true ↔
      ∀ u : {u // place u = v}, (N).tensor u.val (eval.oldAssignment v hidden edgeBits u) = 1 := by
  intro input
  let request (i : Fin owners) :=
    retainedRequest hh hd cmp control alu advice cover start eval ports
      v hidden edgeBits order (ownerOrder.symm i) base mem privateWidth
  change (List.ofFn request).all
    (requestAccepts (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine) (n ^ 20)) =
    true ↔ _
  rw [List.all_eq_true]
  have point (u : {u // place u = v}) :=
    retainedRequest_accepts hh hd cmp control alu advice cover start eval ports
      v hidden edgeBits order eBucket eRelay bucketMachine relayMachine bucket relay profile
      bucketReady relayReady bounded hCount dense u base mem gathered (ready u)
  constructor
  · intro all u
    have index : request (ownerOrder u) ∈ List.ofFn request :=
      List.mem_ofFn.mpr ⟨ownerOrder u, rfl⟩
    apply (point u).mp
    simpa only [request, Equiv.symm_apply_apply] using all _ index
  · intro all request membership
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp membership
    exact (point (ownerOrder.symm i)).mpr (all (ownerOrder.symm i))

end Prepared

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
