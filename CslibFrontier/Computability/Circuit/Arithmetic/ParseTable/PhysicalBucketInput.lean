/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketDescriptor
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketReady
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketDescriptor

/-!
# Physical memory of a private cursor-zero bucket

The shared private cut assembler places the four network words and both
literal sections at the native bucket addresses. Word zero retains the
ordinary input length convention.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Layers Clock
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

/-- The standard input word prefix precedes the first outgoing port. -/
abbrev inputBase : ℕ := 1936 + 1

/-- Number of physical bits in each port. -/
abbrev inputPortSize (h low r k w : ℕ) : ℕ :=
  portSize h low (Clock.tickWidth r k w + Clock.memoryWidth h low w)

/-- The fixed row begins after the four incident words. -/
abbrev inputFixed (h low r k w : ℕ) : ℕ := inputBase + 4 * inputPortSize h low r k w

/-- The clipped values begin after the fixed row and its zero slot. -/
abbrev inputClip (h low r k w : ℕ) : ℕ := inputFixed h low r k w + ((r + 2) * k + (w + 1))

/-- Exact input words emitted by the reusable raw assembler for this bucket. -/
noncomputable def inputWords {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) : List ℕ :=
  frameWords (rawFrame (List.ofFn head)
      (packetRefs (ports := inputPortSize h low r k w) v arcs covers) (publicTape start slice),
    List.ofFn (arcTape arcs bits))

private theorem read_segment {n : ℕ} (before after : List ℕ) (f : Fin n → ℕ) (i : Fin n) :
    (Data.init (before ++ List.ofFn f ++ after) : Data 1936).mem
      (before.length + 1 + i.val) = f i := by
  have hi : i.val < (List.ofFn f).length := by rw [List.length_ofFn]; exact i.isLt
  rw [show before.length + 1 + i.val = (before.length + i.val) + 1 by omega,
    Data.init_mem_succ, List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi, List.getElem_ofFn]
  rfl

private noncomputable def portWords {h low r k w : ℕ} (v : Position h)
    (bits : Arc h → Port h low r k w → Bool) (i : Fin 4) : List ℕ :=
  List.ofFn (fun j : Fin (inputPortSize h low r k w) =>
    (bits (packetArc v i) (portIndex.symm j)).toNat)

private theorem portWords_length {h low r k w : ℕ} (v : Position h)
    (bits : Arc h → Port h low r k w → Bool) (i : Fin 4) :
    (portWords v bits i).length = inputPortSize h low r k w := List.length_ofFn

private def fixedWords {r k w : ℕ} (start : RowAdjacency.Row r k) : List ℕ :=
  List.ofFn (fun j => (BucketLiterals.fixedWord w start j).toNat)

private def clipWords {w : ℕ} (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) : List ℕ :=
  List.ofFn (fun z : Fin (slice.length * w) =>
    let (i, j) := finProdFinEquiv.symm z
    (BitString.highBits w (slice[i]).2.val j).toNat)

private theorem inputWords_eq {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) :
    inputWords head v arcs covers start slice bits =
      List.ofFn head ++ portWords v bits 0 ++ portWords v bits 1 ++ portWords v bits 2 ++
        portWords v bits 3 ++ fixedWords (w := w) start ++ clipWords slice := by
  rw [inputWords, rawFrame_words]
  let D := packetRefs (ports := inputPortSize h low r k w) (fixedSize := (r + 2) * k + (w + 1))
    (clipSize := slice.length * w) v arcs covers
  let pub := publicTape start slice
  let guess := arcTape arcs bits
  have port (i : Fin 4) : List.ofFn (fun j => (FieldRef.read pub guess (D.port i) j).toNat) =
      portWords v bits i := by
    apply congrArg List.ofFn
    funext j
    have h := packetRef_port v arcs covers pub bits i (portIndex.symm j)
    rw [Equiv.apply_symm_apply] at h
    exact congrArg Bool.toNat h
  have fixed : List.ofFn (fun j => (FieldRef.read pub guess D.fixed j).toNat) =
      fixedWords (w := w) start := by
    rw [packetRef_fixed v arcs covers start slice guess, fixedWords]
  have clip : List.ofFn (fun j => (FieldRef.read pub guess D.clipped j).toNat) =
      clipWords slice := by
    apply congrArg List.ofFn
    funext z
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective z
    have h := packetRef_clipped v arcs covers start slice guess i j
    simpa only [clipWords, Equiv.symm_apply_apply] using congrArg Bool.toNat h
  change List.ofFn head ++ packetWords D pub guess = _
  simp only [packetWords, port, fixed, clip, List.append_assoc]

/-- The emitted list ends at the end of the actual clipped literal range. -/
theorem inputWords_length {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) :
    (inputWords head v arcs covers start slice bits).length + 1 =
      inputClip h low r k w + slice.length * w := by
  rw [inputWords_eq]
  simp only [List.length_append, List.length_ofFn, portWords_length, fixedWords, clipWords]
  dsimp only [inputClip, inputFixed, inputBase]
  omega

/-- Each actual port bit is present at its physical scan address. -/
theorem inputWords_port {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) (i : Fin 4) (s : Port h low r k w) :
    (Data.init (inputWords head v arcs covers start slice bits) : Data 1936).mem
      (inputBase + i.val * inputPortSize h low r k w + SlotDirection.ordinal s) =
      (bits (packetArc v i) s).toNat := by
  rw [inputWords_eq, ← portIndex_val s]
  let header := List.ofFn head
  let block := portWords v bits
  let tail := fixedWords (w := w) start ++ clipWords slice
  let j := portIndex s
  have read (p a : List ℕ) (b : Fin 4)
      (addr : inputBase + b.val * inputPortSize h low r k w = p.length + 1 := by
        simp only [header, block, List.length_append, List.length_ofFn, portWords_length, inputBase]
        omega) :
      (Data.init (p ++ block b ++ a) : Data 1936).mem
        (inputBase + b.val * inputPortSize h low r k w + j.val) =
        (bits (packetArc v b) s).toNat := by
    rw [addr]
    simpa only [block, portWords, j, Equiv.symm_apply_apply] using
      (read_segment p a (fun z => (bits (packetArc v b) (portIndex.symm z)).toNat) j)
  fin_cases i
  · simpa only [header, block, tail, j, List.append_assoc] using!
      read header (block 1 ++ block 2 ++ block 3 ++ tail) 0
  · simpa only [header, block, tail, j, List.append_assoc] using!
      read (header ++ block 0) (block 2 ++ block 3 ++ tail) 1
  · simpa only [header, block, tail, j, List.append_assoc] using!
      read (header ++ block 0 ++ block 1) (block 3 ++ tail) 2
  · simpa only [header, block, tail, j, List.append_assoc] using!
      read (header ++ block 0 ++ block 1 ++ block 2) tail 3

/-- The fixed area is the actual public start word. -/
theorem inputWords_fixed {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) (j : Fin ((r + 2) * k + (w + 1))) :
    (Data.init (inputWords head v arcs covers start slice bits) : Data 1936).mem
      (inputFixed h low r k w + j.val) = (BucketLiterals.fixedWord w start j).toNat := by
  let before := List.ofFn head ++ portWords v bits 0 ++ portWords v bits 1 ++ portWords v bits 2 ++
    portWords v bits 3
  have hBefore : before.length + 1 = inputFixed h low r k w := by
    simp only [before, List.length_append, List.length_ofFn, portWords_length]
    dsimp only [inputFixed, inputBase]
    omega
  rw [inputWords_eq, ← hBefore]
  exact read_segment before (clipWords slice)
    (fun j => (BucketLiterals.fixedWord w start j).toNat) j

/-- The clipped area has the issued advice values in physical high-bit-first order. -/
theorem inputWords_clipped {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) (i : Fin slice.length) (j : Fin w) :
    (Data.init (inputWords head v arcs covers start slice bits) : Data 1936).mem
      (inputClip h low r k w + i.val * w + j.val) =
        (BitString.highBits w (slice[i]).2.val j).toNat := by
  let before := List.ofFn head ++ portWords v bits 0 ++ portWords v bits 1 ++ portWords v bits 2 ++
    portWords v bits 3 ++ fixedWords (w := w) start
  have hBefore : before.length + 1 = inputClip h low r k w := by
    simp only [before, List.length_append, List.length_ofFn, portWords_length, fixedWords]
    dsimp only [inputClip, inputFixed, inputBase]
    omega
  have hIndex : (finProdFinEquiv (i, j)).val = i.val * w + j.val := by
    simp only [finProdFinEquiv_apply_val]
    ac_rfl
  rw [inputWords_eq, ← hBefore, Nat.add_assoc, ← hIndex]
  have read := read_segment before []
    (fun z : Fin (slice.length * w) =>
      let (a, b) := finProdFinEquiv.symm z
      (BitString.highBits w (slice[a]).2.val b).toNat) (finProdFinEquiv (i, j))
  simpa only [List.append_nil, clipWords, Equiv.symm_apply_apply] using read

/-- Exact execution clock of the descriptor's read-only native verifier. -/
def inputTicks {h : ℕ} (v : Position h) (low t r k w adviceLength programLength : ℕ) : ℕ :=
  let pre := 2 ^ (h + low) - (adviceLength + t) + adviceLength
  let width := Clock.tickWidth r k w + Clock.memoryWidth h low w
  let E := BucketEvents.physical v.1 v.2 low r k w inputBase
  let G := BucketLiterals.Scan.physical v low r k w inputBase pre
  let launchCost := 55 * inputPortSize h low r k w + 11 * (h * width) +
    23 * (E.rows * E.suffix) + 31 * (G.rows * G.chron) +
    ComparatorLoop.Count h low * (14 * (w + 1 + (h + low)) + 11 * width + 126) + 16
  let columnCost := 110 * k + 9 * programLength + 11 * (w + 1) + 545
  let eventCost := 88 * k + 9 * programLength + 11 * (w + 1) + 16 * EventOutput.probeWidth w + 515
  let replayCost := launchCost + (((r + 2) * (2 ^ low * columnCost + 560) + 2) +
    (2 ^ low * eventCost + 2) + 1) + 1
  let memoryCost := 2 ^ low * (22 * (w + 1) + 33 * w + 170) + 2
  replayCost + (memoryCost + (22 * k + 10) + 1) + 1

/-- The emitted physical descriptor supplies all four port buffers and both public ranges.
The only packet-dependent width bounds are for the total packed words and the relay indices. -/
theorem exec_from_descriptor {h low t r k w m : ℕ} (v : Position h) (hv : v.1.val = 0)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r))
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cover : advice.length + t ≤ 2 ^ (h + low))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
    (start : RowAdjacency.Row r k) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238)
    (memoryScratch : Data 89) (bits : Arc h → Port h low r k w → Bool) :
    let slice := Clock.bucketAdvice h low t advice v.2
    let fixedAt := inputFixed h low r k w
    let tape := inputClip h low r k w
    let head := (initial v low t r k inputBase fixedAt tape advice (fun _ => 0)
      offsetScratch columnScratch eventScratch memoryScratch).regs
    let words := inputWords head v arcs covers start slice bits
    let mem := (Data.init words : Data 1936).mem
    Fits m (fixedAt + 2 * (h + low)) → Fits m (words.length + 1) →
    Fits m (2 ^ (h + low)) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Chronological.Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    (∀ ins ∈ p, Chronological.Fetch.FitsFields m (fields (some ins))) →
    ∃ y, ExecWithin m (code p)
        (initial v low t r k inputBase fixedAt tape advice mem
          offsetScratch columnScratch eventScratch memoryScratch) y
        (inputTicks v low t r k w advice.length p.length) ∧ y.mem = mem ∧
      y.regs verdict ≤ 1 ∧
      y.regs verdict = (Clock.physicalNetwork (Clock.literals h low t advice)
        (Clock.length_literals advice cover) cmp control alu p start BucketTerminal.haltOne).tensor
          v bits := by
  intro slice fixedAt tape head words mem room packet timeFit rFit kFit wFit budget twoFit
    smallFit fieldFit
  have clipEnd : Fits m (tape + slice.length * w) := by
    rw [← inputWords_length head v arcs covers start slice bits]
    exact packet
  have fixedEnd : Fits m (fixedAt + ((r + 2) * k + (w + 1))) :=
    clipEnd.of_le (Nat.le_add_right ..)
  have hRoom : Fits m (inputBase + 4 * inputPortSize h low r k w + 2 * (h + low)) := room
  have hPorts := room.of_le (Nat.le_add_right fixedAt (2 * (h + low)))
  have hReady := BucketLiterals.Scan.physical_ready (r := r) (k := k) (base := inputBase)
    (low := low) (t := t) v advice fixedAt tape timeFit hPorts fixedEnd clipEnd
  let P := RelayScan.physical v.1 low (Clock.tickWidth r k w + Clock.memoryWidth h low w) inputBase
  have hOut (b : Bool) (j : Port h low r k w) :
      mem (P.outBase b + SlotDirection.ordinal j) = (bits (v, b) j).toNat := by
    cases b
    · exact inputWords_port head v arcs covers start slice bits 0 j
    · exact inputWords_port head v arcs covers start slice bits 1 j
  have hInc (b : Bool) (j : Port h low r k w) :
      mem (P.incBase b + SlotDirection.ordinal j) = (bits (incoming v b) j).toNat := by
    cases b
    · exact inputWords_port head v arcs covers start slice bits 2 j
    · exact inputWords_port head v arcs covers start slice bits 3 j
  have hFixed := inputWords_fixed head v arcs covers start slice bits
  have hTape := inputWords_clipped head v arcs covers start slice bits
  have hExec := exec v hv cmp control alu p advice cover dense start fixedAt tape mem
    offsetScratch columnScratch eventScratch memoryScratch bits hRoom timeFit hReady fixedEnd
    rFit kFit wFit budget twoFit smallFit fieldFit hOut hInc hFixed hTape
  have hPre : (Clock.literals h low t advice).length =
      2 ^ (h + low) - (advice.length + t) + advice.length := by
    simp only [Clock.literals, List.length_append, List.length_replicate, List.length_map]
  simpa only [inputTicks, hPre] using! hExec

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
