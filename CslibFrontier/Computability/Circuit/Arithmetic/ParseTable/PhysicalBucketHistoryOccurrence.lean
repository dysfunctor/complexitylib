/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketHistoryInput
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryGatheredRecordReads
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedSourceImage

/-!
# Weighted bucket ports at the recursive terminal addresses

For an original vertex in the first shrinking fiber, follow its four numbered
half-wire keys through a supplied later record transfer. The shared terminal
tape supplies the exact bits at those addresses. The same request length
bound applies using the record count and maximum field width.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput NativeMotifInput.TerminalRecordGather PortRefresh
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.NativeWeightedBucket
open Butterfly.Chronological.Fetch Turing.MultiTapeTM

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r)

variable {W : Type} {final : RecordFamily W}
  (sourceRecords : RecordFamily (NumberedPosition n (shrinkBits j r)))
  {place : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r → W}
  (later : RecordTransfer (step.terminalRecords sourceRecords) final place)
  (terminal : W) (owner : place v = terminal)
  (u : {u // step.place u = v})

/-- The four numbered original half-slots in the weighted verifier port order. -/
def bucketHalfSlot {degree : ℕ} (departure arrival : Bool → Fin degree) :
    Fin 4 → Fin degree ⊕ Fin degree :=
  ![.inl (departure false), .inl (departure true), .inr (arrival false), .inr (arrival true)]

/-- The verifier port order reads the original vertex's two departure
and two arrival half-fields through their actual terminal record embedding. -/
def bucketPortKey (departure arrival : Bool → Fin (2 ^ j)) :
    Fin 4 → final.Address terminal :=
  fun i => step.terminalKeys v sourceRecords later terminal owner
    (step.halfKey v u (bucketHalfSlot departure arrival i))

/-- Build the four tape slices using the actual numerical ordinals of the terminal keys. -/
def bucketPortCuts {count portWidth : ℕ} (layout : FieldTape (final.Address terminal) count)
    (departure arrival : Bool → Fin (2 ^ j))
    (width : ∀ i, layout.width (step.bucketPortKey v sourceRecords later terminal owner u
      departure arrival i) = portWidth) : Fin 4 → Slice layout.extent portWidth :=
  fun i => width i ▸ layout.slice
    (step.bucketPortKey v sourceRecords later terminal owner u departure arrival i)

private theorem castSlice_read {extent a b : ℕ} (slice : Slice extent a) (h : a = b)
    (history : BitString extent) :
    (h ▸ slice : Slice extent b).read history = (h ▸ slice.read history : BitString b) := by
  cases h
  rfl

/-- The slice reads the transported physical record for this original half-wire.
The supplied history memory must contain the packed terminal words. -/
theorem read_bucketPortCuts {count portWidth dst : ℕ}
    (layout : FieldTape (final.Address terminal) count) (departure arrival : Bool → Fin (2 ^ j))
    (width : ∀ i, layout.width (step.bucketPortKey v sourceRecords later terminal owner u
      departure arrival i) = portWidth)
    (words : (a : final.Address terminal) → BitString (layout.width a))
    (mem : ℕ → ℕ) (gathered : readTape layout dst mem = layout.pack words) (i : Fin 4) :
    (step.bucketPortCuts v sourceRecords later terminal owner u layout departure arrival width
      i).read (readTape layout dst mem) =
      (width i ▸ words (step.bucketPortKey v sourceRecords later terminal owner u
        departure arrival i) : BitString portWidth) := by
  let key := step.bucketPortKey v sourceRecords later terminal owner u departure arrival i
  rw [gathered]
  change (width i ▸ layout.slice key : Slice layout.extent portWidth).read (layout.pack words) = _
  rw [castSlice_read, layout.read_slice]

/-- The four incident words of the recursive occurrence form the exact weighted
verifier image. The tape size is charged from its actual record count and field
widths, assuming those records and the initial numbered port assignments are
supplied by the chosen history. -/
theorem bucketFrame_of_gatheredHistory {count h low w k n₀ m T dst maxWidth : ℕ}
    (layout : FieldTape (final.Address terminal) count) (departure arrival : Bool → Fin (2 ^ j))
    (width : ∀ i, layout.width (step.bucketPortKey v sourceRecords later terminal owner u
      departure arrival i) = inputPortSize h low 115 k w)
    (words : (a : final.Address terminal) → BitString (layout.width a))
    (mem : ℕ → ℕ) (gathered : readTape layout dst mem = layout.pack words)
    (bucket : Butterfly.Position h) (head : Fin 1936 → ℕ)
    (start : RowAdjacency.Row 115 k)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Butterfly.Arc h → Butterfly.Clock.Port h low 115 k w → Bool)
    (portWords : ∀ i j,
      (width i ▸ words (step.bucketPortKey v sourceRecords later terminal owner u
          departure arrival i) : BitString (inputPortSize h low 115 k w)) j =
        bits (packetArc bucket i) (portIndex.symm j))
    (nWidth : ∀ a, layout.width a ≤ maxWidth) (nRecords : count * maxWidth ≤ n₀ ^ 2) :
    let cut := step.bucketPortCuts v sourceRecords later terminal owner u layout
      departure arrival width
    let history := readTape layout dst mem
    let p := Butterfly.Memory.ordinary
      Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked.program
    let frame := (historyRawFrame h low head start slice p cut, List.ofFn history)
    let arcs := List.ofFn (packetArc bucket)
    let covers : ∀ i, packetArc bucket i ∈ arcs := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
    frameWords frame =
        inputWords head bucket arcs covers start slice bits ++ ProgramTape.words p ∧
      (∀ i j, (cut i).read history j = bits (packetArc bucket i) (portIndex.symm j)) ∧
      (16 ≤ n₀ → m + 1 ≤ n₀ → T ≤ n₀ ^ 2 →
        (frameWords frame).length + 1 ≤ n₀ ^ 2 →
        Fits m ((frameWords frame).length + 1) → (∀ i, Fits m (head i)) →
        (∀ ins ∈ p, FitsFields m (fields (some ins))) →
        4 * (requestEncoding (m, T, frame)).length + frameCost frame ≤ n₀ ^ 18) := by
  intro cut history p frame arcs covers
  have reads (i) (j) : (cut i).read history j = bits (packetArc bucket i) (portIndex.symm j) :=
    (congrFun (step.read_bucketPortCuts v sourceRecords later terminal owner u layout
      departure arrival width words mem gathered i) j).trans (portWords i j)
  refine ⟨historyRawFrame_words head bucket start slice p cut history bits reads arcs covers,
    reads, fun h16 hm hT hCells hEnd hRegs hFields => ?_⟩
  have hExtent : layout.extent ≤ n₀ ^ 2 := (layout.extent_le maxWidth nWidth).trans nRecords
  exact historyRawFrame_preparation_of_footprint head bucket start slice p cut history bits reads
    h16 hm hT hExtent hCells hEnd hRegs hFields

/-- The fixed native gatherer loads the request's shared tape from supplied
history record cells and preserves the rest of memory. Its output cuts are the
actual four port slices of the original numbered bucket in that history. -/
theorem gatherBucketFrame_exec {count h low w k dst rows clockWidth : ℕ}
    (layout : FieldTape (final.Address terminal) count) (departure arrival : Bool → Fin (2 ^ j))
    (width : ∀ i, layout.width (step.bucketPortKey v sourceRecords later terminal owner u
      departure arrival i) = inputPortSize h low 115 k w)
    (words : (a : final.Address terminal) → BitString (layout.width a))
    (mem : ℕ → ℕ) (source : Fin count → ℕ) (image : RowImage layout rows dst mem source)
    (sourceWords : ∀ i (j : Fin (layout.lengths i)),
      mem (source i + j.val) = (words (layout.order.symm i) j).toNat)
    (hOne : Fits clockWidth 1) (hEnd : Fits clockWidth (dst + layout.extent))
    (bucket : Butterfly.Position h) (head : Fin 1936 → ℕ)
    (start : RowAdjacency.Row 115 k)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Butterfly.Arc h → Butterfly.Clock.Port h low 115 k w → Bool)
    (portWords : ∀ i j,
      (width i ▸ words (step.bucketPortKey v sourceRecords later terminal owner u
          departure arrival i) : BitString (inputPortSize h low 115 k w)) j =
        bits (packetArc bucket i) (portIndex.symm j)) :
    let cut := step.bucketPortCuts v sourceRecords later terminal owner u layout
      departure arrival width
    let p := Butterfly.Memory.ordinary
      Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked.program
    let arcs := List.ofFn (packetArc bucket)
    let covers : ∀ i, packetArc bucket i ∈ arcs := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
    ∃ y, ExecWithin clockWidth code (initial rows count mem) y
        (7 * layout.extent + 13 * count + 2) ∧
      let history := readTape layout dst y.mem
      let frame := (historyRawFrame h low head start slice p cut, List.ofFn history)
      frameWords frame =
        inputWords head bucket arcs covers start slice bits ++ ProgramTape.words p ∧
      (∀ i j, (cut i).read history j = bits (packetArc bucket i) (portIndex.symm j)) ∧
      ∀ q, q < dst ∨ dst + layout.extent ≤ q → y.mem q = mem q := by
  intro cut p arcs covers
  obtain ⟨y, run, packed, frame⟩ := gather_packed_exec layout mem source image words sourceWords
    hOne hEnd
  have reads (i) (j) : (cut i).read (readTape layout dst y.mem) j =
      bits (packetArc bucket i) (portIndex.symm j) :=
    (congrFun (step.read_bucketPortCuts v sourceRecords later terminal owner u layout
      departure arrival width words y.mem packed i) j).trans (portWords i j)
  exact ⟨y, run, historyRawFrame_words head bucket start slice p cut (readTape layout dst y.mem)
    bits reads arcs covers, reads, frame⟩

/-- Fixing a composed prepared contraction's hidden choice supplies the original
bucket's actual half-wire words at the four embedded terminal keys. -/
theorem prepare_bucketPortKey {K E : Type} [Field K]
    {src dst : E → W} {M : WidthNetwork src dst K}
    (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
    (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (recent : PreparedContraction (step.outputNumbering.network term.network) M place final.Address)
    (recentHidden : recent.Hidden terminal)
    (initialHidden : (mid : {z // place z = terminal}) → step.PreparedHidden N term mid.val)
    (bits : (e : E) → BitString (M.width e)) (departure arrival : Bool → Fin (2 ^ j)) :
    let first : PreparedContraction N (step.outputNumbering.network term.network) step.place
        (step.terminalRecords sourceRecords).Address :=
      (step.preparedTerm N term S grid).rekey (fun _ => Sum.inl)
        (fun _ => Sum.elim some (fun _ => none))
    let combined := first.append recent later.embedAt later.recover
    let args := (initialHidden ⟨v, owner⟩).1 (step.fiberEquiv v u)
    ∀ i, combined.prepare terminal (recentHidden, initialHidden) bits
      (step.bucketPortKey v sourceRecords later terminal owner u departure arrival i) =
        (bucketHalfSlot departure arrival i).elim
          (fun slot => some ⟨_, args.1 slot⟩) (fun slot => some ⟨_, args.2 slot⟩) := by
  intro first combined args i
  let mid : {z // place z = terminal} := ⟨v, owner⟩
  let slot := bucketHalfSlot departure arrival i
  have key : step.bucketPortKey v sourceRecords later terminal owner u departure arrival i =
      later.embedAt terminal mid (.inl (step.halfKey v u slot)) := rfl
  have decode := later.recover_embedAt terminal mid (.inl (step.halfKey v u slot))
  simp only [combined, key, PreparedContraction.append, decode, first,
    PreparedContraction.rekey, Sum.elim_inl, Option.bind_some, preparedTerm]
  change step.prepareWord N term v S grid (initialHidden mid)
    (recent.oldAssignment terminal recentHidden bits mid) (step.halfKey v u slot) =
      slot.elim (fun e => some ⟨_, args.1 e⟩) (fun e => some ⟨_, args.2 e⟩)
  cases slot <;> rfl

/-- The typed gather can start at the assembled source memory of a fixed
prepared hidden choice. Presence of the four actual butterfly words supplies
their widths and values in the same terminal address family. -/
theorem gatherBucketFrame_of_preparedChoice {K V E F : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place' : V → W}
    (eval : PreparedContraction N M place' final.Address) (hidden : eval.Hidden terminal)
    (edgeBits : (e : F) → BitString (M.width e))
    {count h low w k clockWidth : ℕ} (order : final.Address terminal ≃ Fin count)
    (departure arrival : Bool → Fin (2 ^ j))
    (bucket : Butterfly.Position h) (head : Fin 1936 → ℕ)
    (start : RowAdjacency.Row 115 k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Butterfly.Arc h → Butterfly.Clock.Port h low 115 k w → Bool)
    (present : ∀ i, eval.prepare terminal hidden edgeBits
      (step.bucketPortKey v sourceRecords later terminal owner u departure arrival i) =
        some ⟨inputPortSize h low 115 k w, fun j => bits (packetArc bucket i) (portIndex.symm j)⟩) :
    let layout := eval.sourceLayout terminal hidden edgeBits order
    let source := eval.sourceMemory terminal hidden edgeBits order
    let output := eval.outputBase terminal hidden edgeBits order
    Fits clockWidth 1 → Fits clockWidth (output + layout.extent) →
    ∃ width : ∀ i, layout.width (step.bucketPortKey v sourceRecords later terminal owner u
        departure arrival i) = inputPortSize h low 115 k w,
      let cut := step.bucketPortCuts v sourceRecords later terminal owner u layout
        departure arrival width
      let p := Butterfly.Memory.ordinary
        Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked.program
      let arcs := List.ofFn (packetArc bucket)
      let covers : ∀ i, packetArc bucket i ∈ arcs := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
      ∃ y, ExecWithin clockWidth code (initial 0 count source) y
          (7 * layout.extent + 13 * count + 2) ∧
        let history := readTape layout output y.mem
        let frame := (historyRawFrame h low head start slice p cut, List.ofFn history)
        frameWords frame =
          inputWords head bucket arcs covers start slice bits ++ ProgramTape.words p ∧
        (∀ i j, (cut i).read history j = bits (packetArc bucket i) (portIndex.symm j)) ∧
        ∀ q, q < output ∨ output + layout.extent ≤ q → y.mem q = source q := by
  intro layout source output hOne hEnd
  let key := step.bucketPortKey v sourceRecords later terminal owner u departure arrival
  let words := eval.sourceWords terminal hidden edgeBits order
  let arcWords (i : Fin 4) : BitString (inputPortSize h low 115 k w) :=
    fun j => bits (packetArc bucket i) (portIndex.symm j)
  have sourceEq (i : Fin 4) :
      eval.sourceWord terminal hidden edgeBits (key i) =
        ⟨inputPortSize h low 115 k w, arcWords i⟩ := by
    rw [PreparedContraction.sourceWord, present i, Option.getD_some]
  let width (i : Fin 4) : layout.width (key i) = inputPortSize h low 115 k w :=
    congrArg Sigma.fst (sourceEq i)
  have portWords (i) (j) : (width i ▸ words (key i) :
      BitString (inputPortSize h low 115 k w)) j = arcWords i j := by
    have cast_eq (a b : PreparedWord) (eq : a = b) :
        (congrArg Sigma.fst eq ▸ a.2) = b.2 := by cases eq; rfl
    exact congrFun (cast_eq _ _ (sourceEq i)) j
  exact ⟨width, step.gatherBucketFrame_exec v sourceRecords later terminal owner u layout
    departure arrival width words source (eval.sourceAddress terminal hidden edgeBits order)
    (eval.sourceMemory_rows terminal hidden edgeBits order)
    (eval.sourceMemory_bits terminal hidden edgeBits order) hOne hEnd bucket head start slice bits
    portWords⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
