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
# The literal leads of the retained owner templates

The retained requests of the fixed dispatcher of original factors have two shapes, on the hidden
and received bits of the local check:

* a cursor-zero owner sends a literal bucket frame followed by the whole packed field tape, which
  the recipe reads by its fields;
* any other owner sends a literal relay header followed by its four old ports, read from the
  packed tape at public offsets, each bit expanded to its framed binary word.

The literal words and offsets are public: they depend on the public advice, the owner and the
field widths of the recipe, not on the hidden choice. This file builds the two literal leads and
the `OwnerTemplate` of a cursor-zero owner.

## Main definitions

* `Recipe.bucketLead`, `Recipe.relayLead`: the literal bucket and relay leads.
* `Recipe.bucketTemplate`: the template of a cursor-zero owner.

## Main results

* `Recipe.bucketRequest_eq_template`: a bucket request is the request of the bucket template.
-/

@[expose] public section

open Cslib.BitString.TapeField

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.NativeWeightedBucket
open Butterfly.Chronological.Fetch SixPartyLayout.NativeMotifInput
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program BorderBucketBounds)
open BinaryLane BinaryLane.NativeRetainedOldFactors BinaryLane.ShrinkVertexStep
open Turing Turing.MultiTapeTM Universal

section Lists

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

end Frames

section Retained

variable {h d low t k w : ℕ} {K W E : Type} [Field K]
  (hh : 2 ≤ h) (hd : 2 ≤ d)
  (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
  (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
  (cover : advice.length + t ≤ 2 ^ (h + low))
  (start : RowAdjacency.Row 115 k)
  {src dst : E → W} {M : WidthNetwork src dst K}
  {place : NumberedPosition h h → W} {records : RecordFamily W}

local notation "P" => Memory.ordinary program

variable (eval : PreparedContraction (paddedButterflyPhysicalNetwork hh hd
    (Clock.literals h low t advice) (Clock.length_literals advice cover) cmp control alu
    (Memory.ordinary program) start (fun a => (BucketTerminal.haltOne a : K)))
    M place records.Address)
  (ports : OriginalPortRecords eval) (v : W) (R : LocalRecipe)
  (order : records.Address v ≃ Fin R.fields.length)

variable {scalars : ℕ} {scalar : Fin scalars → K} {bank : eval.ScalarBank v scalar}
  {recOf : ((e : E) → BitString (M.width e)) → List Bool}
  {lowerRec : {u // place u = v} → ((e : Arc h d h) → BitString ((paddedButterflyPhysicalNetwork
    hh hd (Clock.literals h low t advice) (Clock.length_literals advice cover) cmp control alu
    (Memory.ordinary program) start (fun a => (BucketTerminal.haltOne a : K))).width e)) →
    List Bool}
  {oldOrder : {u // place u = v} ≃ Fin R.oldOut.length}

end Retained

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
