/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketInput
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalProgramTape
import Mathlib.Data.List.GetD
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock
import all CslibFrontier.Computability.WordRAM.Trace.ButterflySlotDirection
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketInput

/-!
# Uniform native weighted bucket with a serialized program

The program words follow the four ports and both literal areas. The instruction
table address and count are read from the initial register prefix. The native
verifier has a single code body for every public program.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Layers Clock
open Chronological.Fetch
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

/-- One weighted verifier for every serialized public program. -/
def serializedCode : Code .exact 1936 := codeWith ProgramTape.code

/-- Addresses depend on the fixed and clipped lengths, and the actual number of instructions. -/
def instructionArea (h low r k w clippedLength instructionCount : ℕ) : ProgramTape.Layout :=
  ⟨inputClip h low r k w + clippedLength * w, instructionCount⟩


/-- The common raw descriptor stores the literal instruction records after the six references. -/
noncomputable def programRawFrame {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (p : List (Jobs.Instruction .exact r)) : RawFrame :=
  { rawFrame (List.ofFn head) (packetRefs (ports := inputPortSize h low r k w) v arcs covers)
      (publicTape start slice) with claim := ProgramTape.words p }

/-- The fixed cut expander emits the exact native input including the appended program. -/
theorem programRawFrame_words {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (p : List (Jobs.Instruction .exact r)) (bits : Arc h → Port h low r k w → Bool) :
    frameWords (programRawFrame (low := low) head v arcs covers start slice p,
      List.ofFn (arcTape arcs bits)) =
      inputWords head v arcs covers start slice bits ++ ProgramTape.words p := by
  rw [programRawFrame, rawFrame_words_suffix, inputWords, rawFrame_words]


/-- Preparing the serialized weighted frame costs a linear scan of its input. -/
theorem programRawFrame_cost_le {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (p : List (Jobs.Instruction .exact r)) (bits : Arc h → Port h low r k w → Bool) :
    let frame := (programRawFrame (low := low) head v arcs covers start slice p,
      List.ofFn (arcTape arcs bits))
    frameCost frame ≤ 120 * ((framedInput frame).length + 1) :=
  rawFrame_cost_le (List.ofFn head) (ProgramTape.words p)
    (packetRefs (ports := inputPortSize h low r k w) v arcs covers)
    (publicTape start slice) (arcTape arcs bits)

/-- The packed input ends exactly after the last serialized opcode record. -/
theorem programRawFrame_length {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (p : List (Jobs.Instruction .exact r)) (bits : Arc h → Port h low r k w → Bool) :
    let frame := (programRawFrame (low := low) head v arcs covers start slice p,
      List.ofFn (arcTape arcs bits))
    (frameWords frame).length + 1 = inputClip h low r k w + slice.length * w + 4 * p.length := by
  intro frame
  have heq : frameWords frame =
      inputWords head v arcs covers start slice bits ++ ProgramTape.words p :=
    programRawFrame_words head v arcs covers start slice p bits
  rw [heq, List.length_append, ProgramTape.words_length, Nat.add_right_comm, inputWords_length]

/-- Explicit clock with thirteen ticks charged for each instruction fetch. -/
def serializedTicks {h : ℕ} (v : Position h) (low t r k w adviceLength : ℕ) : ℕ :=
  let pre := 2 ^ (h + low) - (adviceLength + t) + adviceLength
  let width := Clock.tickWidth r k w + Clock.memoryWidth h low w
  let E := BucketEvents.physical v.1 v.2 low r k w inputBase
  let G := BucketLiterals.Scan.physical v low r k w inputBase pre
  let launchCost := 55 * inputPortSize h low r k w + 11 * (h * width) +
    23 * (E.rows * E.suffix) + 31 * (G.rows * G.chron) +
    ComparatorLoop.Count h low * (14 * (w + 1 + (h + low)) + 11 * width + 126) + 16
  let columnCost := 110 * k + 3 * 13 + 11 * (w + 1) + 533
  let eventCost := 88 * k + 3 * 13 + 11 * (w + 1) + 16 * EventOutput.probeWidth w + 503
  let replayCost := launchCost + (((r + 2) * (2 ^ low * columnCost + 560) + 2) +
    (2 ^ low * eventCost + 2) + 1) + 1
  let memoryCost := 2 ^ low * (22 * (w + 1) + 33 * w + 170) + 2
  replayCost + (memoryCost + (22 * k + 10) + 1) + 1


/-- For fixed register arity, the native weighted verifier's clock is linear in the
number of physical bits on one port. The bound includes every comparator layer. -/
theorem serializedTicks_le_portSize {h : ℕ} (v : Position h)
    (low t r k w adviceLength : ℕ) :
    serializedTicks v low t r k w adviceLength ≤
      3000 * ((r + 2) * inputPortSize h low r k w) := by
  let pre := 2 ^ (h + low) - (adviceLength + t) + adviceLength
  let W := Clock.tickWidth r k w + Clock.memoryWidth h low w
  let S := 2 ^ low
  let D := inputPortSize h low r k w
  let E := BucketEvents.physical v.1 v.2 low r k w inputBase
  let G := BucketLiterals.Scan.physical v low r k w inputBase pre
  have hSlot : S ≤ SlotDirection.cells h low :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hRow : S * W ≤ D := Nat.mul_le_mul_right _ (hSlot.trans (Nat.le_add_right _ _))
  have hCarry : h * W ≤ D := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hCount : ComparatorLoop.Count h low * W ≤ D := by
    have hd : ComparatorLoop.Count h low ≤ SlotDirection.cells h low + h := by
      change (h + low) * (h + low) * S ≤ ((h + low) * (h + low) + 1) * S + h
      exact (Nat.mul_le_mul_right S (Nat.le_add_right _ 1)).trans (Nat.le_add_right _ h)
    exact Nat.mul_le_mul_right W hd
  have hW : 1 ≤ W := by dsimp only [W, Clock.tickWidth]; omega
  have hD : 1 ≤ D :=
    hW.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos low)).trans hRow)
  have hK : k ≤ W :=
    (Nat.le_mul_of_pos_left k (show 0 < r + 2 by omega)).trans (by
      dsimp only [W, Clock.tickWidth]
      omega)
  have hw : w + 1 ≤ W := by dsimp only [W, Clock.tickWidth]; omega
  have hDepth : h + low ≤ W := by dsimp only [W, Clock.memoryWidth]; omega
  have hProbe : EventOutput.probeWidth w ≤ W := by
    dsimp only [W, Clock.tickWidth, EventOutput.outputWidth]
    omega
  have hEventRows : E.rows * E.suffix ≤ D := by
    have hs : E.suffix ≤ W := by
      change (w + 1 + (h + low)) + ((w + 1 + (w + w)) + 1) ≤ W
      dsimp only [W, Clock.memoryWidth, Memory.fields]
      omega
    exact (Nat.mul_le_mul_left S hs).trans hRow
  have hLiteralRows : G.rows * G.chron ≤ D := by
    have hs : G.rows ≤ S := Nat.min_le_left ..
    have hc : G.chron ≤ W := Nat.le_add_right ..
    exact (Nat.mul_le_mul hs hc).trans hRow
  have charge {rows cost factor : ℕ} (hr : rows * W ≤ D) (hc : cost ≤ factor * W) :
      rows * cost ≤ factor * D := by
    calc
      rows * cost ≤ rows * (factor * W) := Nat.mul_le_mul_left _ hc
      _ = factor * (rows * W) := Nat.mul_left_comm ..
      _ ≤ factor * D := Nat.mul_le_mul_left _ hr
  have hCompare : ComparatorLoop.Count h low *
      (14 * (w + 1 + (h + low)) + 11 * W + 126) ≤ 165 * D :=
    charge hCount (by omega)
  let column := 110 * k + 3 * 13 + 11 * (w + 1) + 533
  let event := 88 * k + 3 * 13 + 11 * (w + 1) + 16 * EventOutput.probeWidth w + 503
  have hColumn : (r + 2) * (S * column + 560) ≤ 1253 * ((r + 2) * D) := by
    have hb : S * column ≤ 693 * D := charge hRow (by dsimp only [column]; omega)
    rw [Nat.mul_left_comm 1253]
    refine Nat.mul_le_mul_left _ ?_
    have hfixed : 560 ≤ 560 * D := Nat.le_mul_of_pos_right _ hD
    exact (Nat.add_le_add hb hfixed).trans_eq (Nat.add_mul 693 560 D).symm
  have hEvent : S * event ≤ 657 * D := charge hRow (by dsimp only [event]; omega)
  have hMemory : S * (22 * (w + 1) + 33 * w + 170) ≤ 225 * D := charge hRow (by omega)
  have hKD : k ≤ D := hK.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos low)).trans hRow)
  have hRD : D ≤ (r + 2) * D := Nat.le_mul_of_pos_left _ (by omega)
  change (55 * D + 11 * (h * W) + 23 * (E.rows * E.suffix) + 31 * (G.rows * G.chron) +
      ComparatorLoop.Count h low * (14 * (w + 1 + (h + low)) + 11 * W + 126) + 16) +
      (((r + 2) * (S * column + 560) + 2) + (S * event + 2) + 1) + 1 +
      (S * (22 * (w + 1) + 33 * w + 170) + 2 + (22 * k + 10) + 1) + 1 ≤ 3000 * ((r + 2) * D)
  omega

/-- Appending the program preserves every prior input word at its native address. -/
theorem appended_input_read {r a : ℕ} (pre post : List ℕ) (ha : 0 < a)
    (hend : a ≤ pre.length) :
    (Data.init (pre ++ post) : Data r).mem a = (Data.init pre : Data r).mem a := by
  cases a with
  | zero => omega
  | succ a =>
    rw [Data.init_mem_succ, Data.init_mem_succ, List.getD_append _ _ _ _ (by omega)]

/-- The fixed native code checks the packet and preserves both packet and instruction tape.
The abstract public program specifies the contents of the appended native instruction records. -/
theorem serialized_exec {h low t r k w m : ℕ} (v : Position h) (hv : v.1.val = 0)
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
    let L := instructionArea h low r k w slice.length p.length
    let dispatch := ProgramTape.backend L
    let head := (initialWith dispatch v low t r k inputBase fixedAt tape advice (fun _ => 0)
      offsetScratch columnScratch eventScratch memoryScratch).regs
    let payload := inputWords head v arcs covers start slice bits
    let words := payload ++ ProgramTape.words p
    let mem := (Data.init words : Data 1936).mem
    Fits m (fixedAt + 2 * (h + low)) → Fits m (words.length + 1) →
    Fits m (2 ^ (h + low)) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Chronological.Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    ∃ y, ExecWithin m serializedCode
        (initialWith dispatch v low t r k inputBase fixedAt tape advice mem
          offsetScratch columnScratch eventScratch memoryScratch) y
        (serializedTicks v low t r k w advice.length) ∧ y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      y.regs verdict = (Clock.physicalNetwork (Clock.literals h low t advice)
        (Clock.length_literals advice cover) cmp control alu p start BucketTerminal.haltOne).tensor
          v bits := by
  intro slice fixedAt tape L dispatch head payload words mem room packet timeFit rFit kFit wFit
    budget twoFit smallFit
  have payloadEnd : payload.length + 1 = tape + slice.length * w :=
    inputWords_length head v arcs covers start slice bits
  have clipEnd : Fits m (tape + slice.length * w) := by
    rw [← payloadEnd]
    exact packet.of_le (by simp only [words, List.length_append]; omega)
  have fixedEnd : Fits m (fixedAt + ((r + 2) * k + (w + 1))) :=
    clipEnd.of_le (Nat.le_add_right ..)
  have hPorts := room.of_le (Nat.le_add_right fixedAt (2 * (h + low)))
  have hReady := BucketLiterals.Scan.physical_ready (r := r) (k := k) (base := inputBase)
    (low := low) (t := t) v advice fixedAt tape timeFit hPorts fixedEnd clipEnd
  have programBase : L.base = payload.length + 1 := payloadEnd.symm
  have hImage : ProgramTape.Image L p mem := by
    have hL : L = ⟨payload.length + 1, p.length⟩ := by
      change ProgramTape.Layout.mk L.base p.length = _
      exact congrArg (fun a => ProgramTape.Layout.mk a p.length) programBase
    rw [hL]
    exact ProgramTape.image_init payload p
  have programEnd : Fits m (L.base + 4 * L.count) := by
    change Fits m (L.base + 4 * p.length)
    rw [programBase, ← ProgramTape.words_length p]
    simpa only [words, List.length_append, Nat.add_right_comm] using packet
  have sound := ProgramTape.backend_sound L p mem hImage programEnd
  let P := RelayScan.physical v.1 low (Clock.tickWidth r k w + Clock.memoryWidth h low w) inputBase
  have hPort (i : Fin 4) (j : Port h low r k w) :
      mem (inputBase + i.val * inputPortSize h low r k w + SlotDirection.ordinal j) =
        (bits (packetArc v i) j).toNat := by
    have hJ : SlotDirection.ordinal j < inputPortSize h low r k w :=
      portIndex_val j ▸ (portIndex j).isLt
    have hI := Nat.mul_le_mul_right (inputPortSize h low r k w) i.isLt
    have hEnd : inputBase + i.val * inputPortSize h low r k w + SlotDirection.ordinal j ≤
        payload.length := by
      dsimp only [tape, inputClip, inputFixed, inputBase] at payloadEnd
      dsimp only [inputBase]
      rw [Nat.succ_mul] at hI
      omega
    exact (appended_input_read payload (ProgramTape.words p) (by dsimp only [inputBase]; omega)
      hEnd).trans (inputWords_port head v arcs covers start slice bits i j)
  have hOut (b : Bool) (j : Port h low r k w) :
      mem (P.outBase b + SlotDirection.ordinal j) = (bits (v, b) j).toNat := by
    cases b
    · exact hPort 0 j
    · exact hPort 1 j
  have hInc (b : Bool) (j : Port h low r k w) :
      mem (P.incBase b + SlotDirection.ordinal j) = (bits (incoming v b) j).toNat := by
    cases b
    · exact hPort 2 j
    · exact hPort 3 j
  have hFixed (j : Fin ((r + 2) * k + (w + 1))) :
      mem (fixedAt + j.val) = (BucketLiterals.fixedWord w start j).toNat := by
    have hEnd : fixedAt + j.val ≤ payload.length := by
      have hj := j.isLt
      dsimp only [tape, inputClip] at payloadEnd
      omega
    exact (appended_input_read payload (ProgramTape.words p)
      (by dsimp only [fixedAt, inputFixed, inputBase]; omega) hEnd).trans
      (inputWords_fixed head v arcs covers start slice bits j)
  have hTape (i : Fin slice.length) (j : Fin w) :
      mem (tape + i.val * w + j.val) = (BitString.highBits w (slice[i]).2.val j).toNat := by
    have hIndex : (finProdFinEquiv (i, j)).val = i.val * w + j.val := by
      simp only [finProdFinEquiv_apply_val]
      ac_rfl
    have hj := (finProdFinEquiv (i, j)).isLt
    rw [hIndex] at hj
    have hEnd : tape + i.val * w + j.val ≤ payload.length := by omega
    exact (appended_input_read payload (ProgramTape.words p)
      (by dsimp only [tape, inputClip, inputFixed, inputBase]; omega) hEnd).trans
      (inputWords_clipped head v arcs covers start slice bits i j)
  have hRun := exec_with dispatch v hv cmp control alu p advice cover dense start fixedAt tape mem
    offsetScratch columnScratch eventScratch memoryScratch bits room timeFit hReady fixedEnd
      rFit kFit wFit budget twoFit smallFit sound hOut hInc hFixed hTape
  have hPre : (Clock.literals h low t advice).length =
      2 ^ (h + low) - (advice.length + t) + advice.length := by
    simp only [Clock.literals, List.length_append, List.length_replicate, List.length_map]
  simpa only [serializedCode, serializedTicks, ProgramTape.backend, hPre] using! hRun

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
