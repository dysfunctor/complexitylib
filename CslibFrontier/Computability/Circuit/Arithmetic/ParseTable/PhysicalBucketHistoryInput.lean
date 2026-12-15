/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketBorderMachine
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketInput
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketDescriptor

/-!
# A weighted bucket request referencing a shared history tape

The request identifies each incident word by its exact physical slice. The
public fixed prefix and clipped advice use the existing literal tape. The
expanded words agree with the verifier's ordinary four-port picture. The
encoded charge includes the full supplied history tape.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Layers Clock Chronological.Fetch Turing.MultiTapeTM
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

/-- The four supplied references read the shared history tape. The exterior
tape still consists of the fixed prefix and clipped advice words. -/
def historyPacketRefs {ports fixedSize clipSize hidden : ℕ}
    (cut : Fin 4 → Slice hidden ports) :
    PacketRefs ports fixedSize clipSize (fixedSize + clipSize) hidden where
  port i := .internal (cut i)
  fixed := .exterior ⟨0, by omega⟩
  clipped := .exterior ⟨fixedSize, le_rfl⟩

/-- Serialize a bucket whose port fields are slices of a supplied history tape. -/
noncomputable def historyRawFrame {r k w hidden : ℕ} (h low : ℕ) (head : Fin 1936 → ℕ)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (p : List (Jobs.Instruction .exact r))
    (cut : Fin 4 → Slice hidden (inputPortSize h low r k w)) : RawFrame :=
  { rawFrame (List.ofFn head) (historyPacketRefs cut) (publicTape start slice) with
    claim := ProgramTape.words p }

/-- If the four referenced slices are the actual incident arc words, the
private expander produces the exact verifier image with its opcode table. -/
theorem historyRawFrame_words {h low r k w hidden : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (start : RowAdjacency.Row r k)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (p : List (Jobs.Instruction .exact r))
    (cut : Fin 4 → Slice hidden (inputPortSize h low r k w)) (tape : BitString hidden)
    (bits : Arc h → Port h low r k w → Bool)
    (hCut : ∀ i j, (cut i).read tape j = bits (packetArc v i) (portIndex.symm j))
    (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs) :
    frameWords (historyRawFrame h low head start slice p cut, List.ofFn tape) =
      inputWords head v arcs covers start slice bits ++ ProgramTape.words p := by
  rw [historyRawFrame, rawFrame_words_suffix, inputWords, rawFrame_words]
  let pub := publicTape start slice
  let D := inputPortSize h low r k w
  let localRefs := historyPacketRefs (fixedSize := (r + 2) * k + (w + 1))
    (clipSize := slice.length * w) cut
  let originalRefs := packetRefs (ports := D) (fixedSize := (r + 2) * k + (w + 1))
    (clipSize := slice.length * w) v arcs covers
  have hRefs (i : Fin 4) :
      FieldRef.read pub tape (localRefs.port i) =
        FieldRef.read pub (arcTape arcs bits) (originalRefs.port i) := by
    funext j
    change (cut i).read tape j = _
    rw [hCut]
    have read := packetRef_port v arcs covers pub bits i (portIndex.symm j)
    rw [Equiv.apply_symm_apply] at read
    exact read.symm
  have hFixed : FieldRef.read pub tape localRefs.fixed =
      FieldRef.read pub (arcTape arcs bits) originalRefs.fixed := rfl
  have hClip : FieldRef.read pub tape localRefs.clipped =
      FieldRef.read pub (arcTape arcs bits) originalRefs.clipped := rfl
  change List.ofFn head ++ packetWords localRefs pub tape ++ ProgramTape.words p =
    List.ofFn head ++ packetWords originalRefs pub (arcTape arcs bits) ++ ProgramTape.words p
  simp only [packetWords, hRefs, hFixed, hClip]
  rfl

/-- The expanded native input has the same length as its four-port image. The
complete shared tape is charged separately in the serialized request. -/
theorem historyRawFrame_length {h low r k w hidden : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (start : RowAdjacency.Row r k)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (p : List (Jobs.Instruction .exact r))
    (cut : Fin 4 → Slice hidden (inputPortSize h low r k w)) (tape : BitString hidden)
    (bits : Arc h → Port h low r k w → Bool)
    (hCut : ∀ i j, (cut i).read tape j = bits (packetArc v i) (portIndex.symm j)) :
    let frame := (historyRawFrame h low head start slice p cut, List.ofFn tape)
    (frameWords frame).length + 1 = inputClip h low r k w + slice.length * w + 4 * p.length := by
  intro frame
  let arcs := List.ofFn (packetArc v)
  have covers (i : Fin 4) : packetArc v i ∈ arcs := List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [historyRawFrame_words head v start slice p cut tape bits hCut arcs covers,
    List.length_append, ProgramTape.words_length, Nat.add_right_comm, inputWords_length]

/-- The frame expander runs on the supplied bit tape itself. Its cost is at
most linear in the serialized descriptor and tape length. -/
theorem historyRawFrame_cost_le {h low r k w hidden : ℕ} (head : Fin 1936 → ℕ)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (p : List (Jobs.Instruction .exact r))
    (cut : Fin 4 → Slice hidden (inputPortSize h low r k w)) (tape : BitString hidden) :
    let frame := (historyRawFrame h low head start slice p cut, List.ofFn tape)
    frameCost frame ≤ 120 * ((framedInput frame).length + 1) :=
  rawFrame_cost_le (List.ofFn head) (ProgramTape.words p) (historyPacketRefs cut)
    (publicTape start slice) tape

/-- The honest shared history request satisfies the private preparation budget
from its packed word profile and the bit count of the supplied history tape. -/
theorem historyRawFrame_preparation_of_footprint {h low r k w hidden m n T : ℕ}
    (head : Fin 1936 → ℕ) (v : Position h) (start : RowAdjacency.Row r k)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (p : List (Jobs.Instruction .exact r))
    (cut : Fin 4 → Slice hidden (inputPortSize h low r k w)) (tape : BitString hidden)
    (bits : Arc h → Port h low r k w → Bool)
    (hCut : ∀ i j, (cut i).read tape j = bits (packetArc v i) (portIndex.symm j)) :
    let frame := (historyRawFrame h low head start slice p cut, List.ofFn tape)
    16 ≤ n → m + 1 ≤ n → T ≤ n ^ 2 → hidden ≤ n ^ 2 →
    (frameWords frame).length + 1 ≤ n ^ 2 → Fits m ((frameWords frame).length + 1) →
    (∀ i, Fits m (head i)) → (∀ ins ∈ p, FitsFields m (fields (some ins))) →
    4 * (requestEncoding (m, T, frame)).length + frameCost frame ≤ n ^ 18 := by
  intro frame hn hm hT hHidden hCells hEnd hRegs hFields
  exact packet_preparation_of_footprint head p (historyPacketRefs cut)
    (publicTape start slice) tape (historyRawFrame_length head v start slice p cut tape bits hCut)
    hn hm hT hCells hEnd hRegs hFields (.inl hHidden)

/-- One private binary machine evaluates the exact weighted factor directly on
the request referencing the supplied history tape. The tape and its matching
incident fields are inputs. The four fields are expanded by the machine. -/
theorem exists_history_private_machine :
    ∃ (n₀ tapes : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM tapes Bool Q),
      ∀ {h low t r k w m hidden : ℕ} (n : ℕ) (v : Position h) (hv : v.1.val = 0)
        (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
        (p : List (Jobs.Instruction .exact r))
        (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
        (cover : advice.length + t ≤ 2 ^ (h + low))
        (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
        (start : RowAdjacency.Row r k)
        (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238)
        (memoryScratch : Data 89) (bits : Arc h → Port h low r k w → Bool)
        (cut : Fin 4 → Slice hidden (inputPortSize h low r k w)) (history : BitString hidden)
        (hCut : ∀ i j, (cut i).read history j = bits (packetArc v i) (portIndex.symm j)),
        let slice := Clock.bucketAdvice h low t advice v.2
        let fixedAt := inputFixed h low r k w
        let tape := inputClip h low r k w
        let L := instructionArea h low r k w slice.length p.length
        let dispatch := ProgramTape.backend L
        let head := (initialWith dispatch v low t r k inputBase fixedAt tape advice (fun _ => 0)
          offsetScratch columnScratch eventScratch memoryScratch).regs
        let frame := (historyRawFrame h low head start slice p cut, List.ofFn history)
        let T := 3878 + serializedTicks v low t r k w advice.length
        n₀ ≤ n → 16 ≤ n → Fits m (fixedAt + 2 * (h + low)) →
        Fits m ((frameWords frame).length + 1) →
        (∀ i, Fits m (head i)) → Fits m (2 ^ (h + low)) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
        Fits m (Chronological.Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
        (∀ ins ∈ p, FitsFields m (fields (some ins))) →
        (frameWords frame).length + 1 ≤ n ^ 2 → T ≤ n ^ 2 → m + 1 ≤ n → hidden ≤ n ^ 2 →
        let last := tm.runFrom (tm.initCfg (requestEncoding (m, T, frame))) (n ^ 20)
        last.Halted ∧ last.output = encNat
          ((Clock.physicalNetwork (Clock.literals h low t advice)
            (Clock.length_literals advice cover) cmp control alu p start
              BucketTerminal.haltOne).tensor v bits) := by
  obtain ⟨n₀, tapes, Q, finite, tm, machine⟩ := exists_serialized_private_machine
  refine ⟨n₀, tapes, Q, finite, tm, ?_⟩
  intro h low t r k w m hidden n v hv cmp control alu p advice cover dense start
    offsetScratch columnScratch eventScratch memoryScratch bits cut history hCut
    slice fixedAt tape L dispatch head frame T
    hThreshold h16 hRoom hEnd hHead hTime hRows hK hW hArith hTwo hSmall hFields hCells hTicks
    hWidth hHistory last
  let arcs := List.ofFn (packetArc v)
  have covers (i : Fin 4) : packetArc v i ∈ arcs := List.mem_ofFn.mpr ⟨i, rfl⟩
  let words := inputWords head v arcs covers start slice bits ++ ProgramTape.words p
  have heq : frameWords frame = words :=
    historyRawFrame_words head v start slice p cut history bits hCut arcs covers
  have hEnd' : Fits m (words.length + 1) := heq ▸ hEnd
  have hFits : InputFits m words :=
    inputWords_program_fits head v arcs covers start slice bits p hEnd' hHead hFields
  obtain ⟨y, hRun, _, _, hValue⟩ := serializedInputCode_exec v hv cmp control alu p advice cover
    dense start arcs covers offsetScratch columnScratch eventScratch memoryScratch bits hRoom hEnd'
      hHead hTime hRows hK hW hArith hTwo hSmall hFields
  have execution := serializedProcessor_exec words y hRun
  rw [Nat.add_right_comm 3877 _ 1] at execution
  have hSetup : 4 * (requestEncoding (m, T, frame)).length + frameCost frame ≤ n ^ 18 :=
    historyRawFrame_preparation_of_footprint head v start slice p cut history bits hCut
      h16 hWidth hTicks hHistory hCells hEnd hHead hFields
  obtain ⟨halt, out⟩ := machine n m T frame (y.regs inputVerdict) hThreshold
    (heq.symm ▸ hFits) (heq.symm ▸ execution) (Nat.le_of_succ_le hCells) hTicks hWidth hSetup
  exact ⟨halt, out.trans (congrArg encNat hValue)⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
