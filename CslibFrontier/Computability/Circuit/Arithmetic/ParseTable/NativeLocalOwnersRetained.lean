/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalOwners
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedRelayBudget
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOldFactorDispatch
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedOldFactors
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketHistoryInput
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketDescriptor
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeLayout

/-!
# The retained owner requests are owner templates

At a terminal position whose recipe represents the prepared contraction, each retained request of
the fixed dispatcher of original factors (`retainedRequest`) is the request of an explicit
`OwnerTemplate` on the hidden and received bits of the local check:

* a cursor-zero owner sends a literal bucket frame followed by the whole packed field tape, which
  the recipe reads by its fields;
* any other owner sends a literal relay header followed by its four old ports, read from the
  packed tape at public offsets, each bit expanded to its framed binary word.

The literal words and offsets are public: they depend on the public advice, the owner and the
field widths of the recipe, not on the hidden choice.

## Main definitions

* `Recipe.bucketTemplate`, `Recipe.relayTemplate`: the two template shapes.
* `Recipe.retainedTemplate`, `Recipe.retainedPlan`: the template of each owner and the plan in a
  given owner order.

## Main results

* `Recipe.retainedRequest_eq_template`: each retained request is its template on the local bits.
* `Recipe.ownerVerdict_iff`: the owner verdict of the plan accepts exactly when every owned old
  factor is one.
* `Recipe.tensor_eq_ownerRecipeCounts`: `Recipe.tensor_eq_recipeCounts` with the owner verdict as
  its old factors.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.NativeWeightedBucket
open Butterfly.Chronological.Fetch SixPartyLayout.NativeMotifInput
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program BorderBucketBounds)
open BinaryLane BinaryLane.NativeRetainedOldFactors BinaryLane.ShrinkVertexStep
open Turing Turing.MultiTapeTM Universal

section Lists

/-- A slice of a tape, read as a list, is a window of the listed tape. -/
theorem take_drop_ofFn_slice {extent n : ℕ} (s : Slice extent n) (tape : BitString extent) :
    ((List.ofFn tape).drop s.start).take n = List.ofFn (s.read tape) := by
  have hlen : ((List.ofFn tape).drop s.start).length ≥ n := by
    have := s.endpoint
    simp only [List.length_drop, List.length_ofFn]
    omega
  apply List.ext_getElem
  · simp only [List.length_take, Nat.min_eq_left hlen, List.length_ofFn]
  · intro i _ _
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, Slice.read]

/-- Framed binary words of the bits of a list, as `toNat` numbers, are expanded bit by bit. -/
theorem encList_map_toNat (bits : List Bool) :
    encList encNat (bits.map Bool.toNat) =
      bits.flatMap fun b => if b then delimit (encNat 1) else delimit (encNat 0) := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    rw [List.map_cons, encList_cons, ih, List.flatMap_cons]
    cases b <;> rfl

end Lists

section Frames

/-- The serialized bucket frame depends on its four port slices only through their starts. -/
theorem historyRawFrame_congr {r k w e e' : ℕ} (h low : ℕ) (head : Fin 1936 → ℕ)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (p : List (Jobs.Instruction .exact r)) (c : Fin 4 → Slice e (inputPortSize h low r k w))
    (c' : Fin 4 → Slice e' (inputPortSize h low r k w)) (hs : ∀ i, (c i).start = (c' i).start) :
    historyRawFrame h low head start slice p c = historyRawFrame h low head start slice p c' := by
  have cuts : (historyRawFrame h low head start slice p c).cuts =
      (historyRawFrame h low head start slice p c').cuts := by
    funext i
    fin_cases i
    · change (⟨true, (c 0).start, _, 0⟩ : RawCut) = ⟨true, (c' 0).start, _, 0⟩
      rw [hs]
    · change (⟨true, (c 1).start, _, 0⟩ : RawCut) = ⟨true, (c' 1).start, _, 0⟩
      rw [hs]
    · change (⟨true, (c 2).start, _, 0⟩ : RawCut) = ⟨true, (c' 2).start, _, 0⟩
      rw [hs]
    · change (⟨true, (c 3).start, _, 0⟩ : RawCut) = ⟨true, (c' 3).start, _, 0⟩
      rw [hs]
    all_goals rfl
  unfold historyRawFrame at cuts ⊢
  simp only [rawFrame] at cuts ⊢
  rw [cuts]

/-- Four port slices at explicit starts, in a tape just long enough for all of them. -/
def startCuts (port : ℕ) (starts : Fin 4 → ℕ) :
    Fin 4 → Slice ((∑ i, starts i) + port) port :=
  fun i => ⟨starts i, Nat.add_le_add_right
    (Finset.single_le_sum (fun j _ => Nat.zero_le (starts j)) (Finset.mem_univ i)) port⟩

local notation "P" => Memory.ordinary program

/-- The literal bucket request of the original bucket `bucket` before its packed tape: the unary
word width, the binary clock and the framed raw frame with port slices at `starts`. -/
noncomputable def bucketLead (h low t k w : ℕ) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (start : RowAdjacency.Row 115 k) (bucket : Position h) (starts : Fin 4 → ℕ) : List Bool :=
  let slice := Clock.bucketAdvice h low t advice bucket.2
  let fixedAt := inputFixed h low 115 k w
  let tape := inputClip h low 115 k w
  let dispatch := ProgramTape.backend (instructionArea h low 115 k w slice.length (P).length)
  let zero q : Data q := ⟨fun _ => 0, fun _ => 0⟩
  let head := (initialWith dispatch bucket low t 115 k inputBase fixedAt tape advice
    (fun _ => 0) (zero 267) (zero 544) (zero 238) (zero 89)).regs
  let frame := historyRawFrame h low head start slice P
    (startCuts (inputPortSize h low 115 k w) starts)
  let ticks := 3878 + serializedTicks bucket low t 115 k w advice.length
  delimit (encUnary (2 * w + 16)) ++ delimit (encNat ticks) ++ delimit (RawFrame.encoding frame)

/-- The bucket template: the literal lead, then the packed tape `tape` bit by bit. -/
noncomputable def bucketTemplate (h low t k w : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (start : RowAdjacency.Row 115 k)
    (bucket : Position h) (starts : Fin 4 → ℕ) (tape : List Src) : OwnerTemplate :=
  ⟨false, bucketLead h low t k w advice start bucket starts, tape, [false], [true]⟩

/-- The literal relay request of the original relay `pos` before its ports: the unary private
width, the binary clock and the framed initial registers. -/
def relayLead (h low k w : ℕ) (pos : Position h) (privateWidth : ℕ) : List Bool :=
  let L := RelayScan.physical pos.1 low (tickWidth 115 k w + memoryWidth h low w) relayBase
  delimit (encUnary privateWidth) ++ delimit (encNat (55 * inputPortSize h low 115 k w + 58)) ++
    encList encNat (List.ofFn (RelayScan.initial L (fun _ => 0)).regs)

/-- The relay template: the literal lead, then the four port windows of the packed tape `tape` at
`starts`, each bit expanded to the framed binary word of `0` or `1`. -/
def relayTemplate (h low k w : ℕ) (pos : Position h) (privateWidth : ℕ) (starts : Fin 4 → ℕ)
    (tape : List Src) : OwnerTemplate :=
  ⟨true, relayLead h low k w pos privateWidth,
    (List.finRange 4).flatMap fun i => (tape.drop (starts i)).take (inputPortSize h low 115 k w),
    delimit (encNat 0), delimit (encNat 1)⟩

/-- A bucket request on port slices at `starts` of a tape read by the sources `tapeSrc` is the
request of the bucket template. -/
theorem bucketRequest_eq_template {h low t k w e : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (start : RowAdjacency.Row 115 k)
    (bucket : Position h) (starts : Fin 4 → ℕ) (tapeSrc : List Src) (env : Env)
    (cut : Fin 4 → Slice e (inputPortSize h low 115 k w)) (tape : BitString e)
    (hs : ∀ i, (cut i).start = starts i) (htape : List.ofFn tape = Src.readAll env tapeSrc) :
    let slice := Clock.bucketAdvice h low t advice bucket.2
    let fixedAt := inputFixed h low 115 k w
    let clip := inputClip h low 115 k w
    let dispatch := ProgramTape.backend (instructionArea h low 115 k w slice.length (P).length)
    let zero q : Data q := ⟨fun _ => 0, fun _ => 0⟩
    let head := (initialWith dispatch bucket low t 115 k inputBase fixedAt clip advice
      (fun _ => 0) (zero 267) (zero 544) (zero 238) (zero 89)).regs
    let frame := (historyRawFrame h low head start slice P cut, List.ofFn tape)
    let ticks := 3878 + serializedTicks bucket low t 115 k w advice.length
    ((false, requestEncoding (2 * w + 16, ticks, frame)) : TaggedRequest) =
      (bucketTemplate h low t k w advice start bucket starts tapeSrc).request env := by
  intro slice fixedAt clip dispatch zero head frame ticks
  have hframe : historyRawFrame h low head start slice P cut =
      historyRawFrame h low head start slice P (startCuts (inputPortSize h low 115 k w) starts) :=
    historyRawFrame_congr h low head start slice P _ _ hs
  unfold bucketTemplate OwnerTemplate.request
  rw [expand_singletons, ← htape]
  simp only [frame, hframe, bucketLead, encProd_apply, framedInput, List.append_assoc]
  rfl

/-- A relay request on port slices at `starts` of a tape read by the sources `tapeSrc` is the
request of the relay template. -/
theorem relayRequest_eq_template {h low k w e : ℕ} (pos : Position h) (privateWidth : ℕ)
    (starts : Fin 4 → ℕ) (tapeSrc : List Src) (env : Env)
    (cut : Fin 4 → Slice e (inputPortSize h low 115 k w)) (tape : BitString e)
    (hs : ∀ i, (cut i).start = starts i) (htape : List.ofFn tape = Src.readAll env tapeSrc) :
    ((true, RelayScan.requestEncoding (privateWidth, 55 * inputPortSize h low 115 k w + 58,
      relayWords pos (fun j => (cut j).read tape))) : TaggedRequest) =
      (relayTemplate h low k w pos privateWidth starts tapeSrc).request env := by
  unfold relayTemplate OwnerTemplate.request OwnerTemplate.expand
  have ports : Src.readAll env ((List.finRange 4).flatMap fun i =>
      (tapeSrc.drop (starts i)).take (inputPortSize h low 115 k w)) =
      (List.finRange 4).flatMap fun i => List.ofFn ((cut i).read tape) := by
    simp only [Src.readAll, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.map_take, List.map_drop, ← Src.readAll, ← htape, ← hs i,
      take_drop_ofFn_slice]
  rw [ports]
  have words : relayWords pos (fun j => (cut j).read tape) =
      List.ofFn (RelayScan.initial (RelayScan.physical pos.1 low
        (tickWidth 115 k w + memoryWidth h low w) relayBase) (fun _ => 0)).regs ++
      ((List.finRange 4).flatMap fun i => List.ofFn ((cut i).read tape)).map Bool.toNat := by
    simp only [relayWords, List.map_flatMap, List.map_ofFn]
    rfl
  rw [words]
  simp only [RelayScan.requestEncoding, encProd_apply, encList_append, encList_map_toNat,
    relayLead, List.append_assoc]

end Frames

section Retained

/-- A memory holding the bits of a tape as `0` and `1` from address zero. -/
def bitMemory {n : ℕ} (tape : BitString n) (a : ℕ) : ℕ :=
  if h : a < n then (tape ⟨a, h⟩).toNat else 0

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
  (ports : OriginalPortRecords eval) (v : W) (R : LocalRecipe)
  (order : records.Address v ≃ Fin R.fields.length)

/-- The packed-tape start of each of the four old ports of an owner: the total width of the
fields of the recipe before the field of its terminal key. -/
def ownerStarts (u : {u // place u = v}) (i : Fin 4) : ℕ :=
  Packing.offset (fun j : Fin R.fields.length => R.fields[j].length) id
    (order (ports.key v u (bucketHalfSlot (butterflyPortSlot hd) (butterflyPortSlot hd) i)))

/-- The template of an owner: the bucket template at cursor zero and the relay template
elsewhere, both over the packed field tape of the recipe. -/
noncomputable def retainedTemplate (u : {u // place u = v}) : OwnerTemplate :=
  if u.val.1.val = 0 then
    bucketTemplate h low t k w advice start (oldPosition v u)
      (ownerStarts hh hd cmp control alu advice cover start eval ports v R order u)
      R.fields.flatten
  else
    relayTemplate h low k w (oldPosition v u) (2 * w + 16)
      (ownerStarts hh hd cmp control alu advice cover start eval ports v R order u)
      R.fields.flatten

/-- The plan of owner templates in a given owner order. -/
noncomputable def retainedPlan {owners : ℕ} (ownerOrder : {u // place u = v} ≃ Fin owners) :
    List OwnerTemplate :=
  List.ofFn fun i =>
    retainedTemplate hh hd cmp control alu advice cover start eval ports v R order
      (ownerOrder.symm i)

variable {scalars : ℕ} {scalar : Fin scalars → K} {bank : eval.ScalarBank v scalar}
  {recOf : ((e : E) → BitString (M.width e)) → List Bool}
  {lowerRec : {u // place u = v} → ((e : Arc h d h) → BitString ((paddedButterflyPhysicalNetwork
    hh hd (Clock.literals h low t advice) (Clock.length_literals advice cover) cmp control alu
    (Memory.ordinary program) start (fun a => (BucketTerminal.haltOne a : K))).width e)) →
    List Bool}
  {oldOrder : {u // place u = v} ≃ Fin R.oldOut.length}

/-- The widths of the prepared fields are the lengths of the fields of a representing recipe. -/
theorem sourceLayout_width_of_represents
    (rep : Represents R eval v bank recOf lowerRec order oldOrder) (z : eval.Hidden v)
    (bits : (e : E) → BitString (M.width e)) (a : records.Address v) :
    (eval.sourceLayout v z bits order).width a = R.fields[order a].length := by
  have same := congrArg List.length (rep.field z bits a)
  rw [List.length_ofFn, Src.length_readAll] at same
  exact same

/-- The numbered widths of the prepared fields are the lengths of the fields of the recipe. -/
theorem sourceLayout_lengths_of_represents
    (rep : Represents R eval v bank recOf lowerRec order oldOrder) (z : eval.Hidden v)
    (bits : (e : E) → BitString (M.width e)) :
    (eval.sourceLayout v z bits order).lengths = fun j => R.fields[j].length := by
  funext j
  change (eval.sourceLayout v z bits order).width (order.symm j) = _
  simp only [sourceLayout_width_of_represents hh hd cmp control alu advice cover start eval v R
    order rep, Equiv.apply_symm_apply]

/-- The packed field tape is read by the concatenated fields of a representing recipe. -/
theorem ofFn_sourcePack_of_represents
    (rep : Represents R eval v bank recOf lowerRec order oldOrder) (z : eval.Hidden v)
    (bits : (e : E) → BitString (M.width e)) :
    List.ofFn ((eval.sourceLayout v z bits order).pack (eval.sourceWords v z bits order)) =
      Src.readAll (List.ofFn (rep.word z), recOf bits) R.fields.flatten := by
  have field (i : Fin R.fields.length) :
      List.ofFn (eval.sourceWords v z bits order ((eval.sourceLayout v z bits order).order.symm i))
        = Src.readAll (List.ofFn (rep.word z), recOf bits) R.fields[i] := by
    have := rep.field z bits (order.symm i)
    simp only [Equiv.apply_symm_apply] at this
    exact this
  have rows : (List.ofFn fun i => List.ofFn (eval.sourceWords v z bits order
      ((eval.sourceLayout v z bits order).order.symm i))) =
      R.fields.map (Src.readAll (List.ofFn (rep.word z), recOf bits)) := by
    rw [← List.ofFn_getElem_eq_map]
    exact congrArg List.ofFn (funext field)
  refine (ofFn_sliceFields_symm (eval.sourceLayout v z bits order).lengths
    (fun i => eval.sourceWords v z bits order
      ((eval.sourceLayout v z bits order).order.symm i))).trans
    ((congrArg List.flatten rows).trans ?_)
  rw [Src.readAll, List.map_flatten]
  rfl

end Retained

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
