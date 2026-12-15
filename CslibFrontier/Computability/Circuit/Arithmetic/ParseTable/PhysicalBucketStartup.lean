/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketProgramInput
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorPrivateMachine
import CslibFrontier.Computability.WordRAM.Turing
import Mathlib.Data.List.GetD
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketInput
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyNativeWeightedBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketReplay
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLaunch
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketTerminal
import all CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnReplay
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalEventCaller
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalPrepare
import all CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryRead

/-!
# Native startup from the private bucket word list

The generic read-only argument loader sets the private verifier's registers
from the serialized input. In particular the private guess contributes only
the physical port words.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Layers Clock Chronological.Fetch
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

private abbrev bank : Fin 1936 → Fin 1938 := Fin.castAdd 2
private abbrev frontier : Fin 1938 := 1936
private abbrev pointer : Fin 1938 := 1937

/-- The verdict register after loading the standard private input prefix. -/
abbrev inputVerdict : Fin 1938 := Fin.castAdd 2 verdict

/-- Read the native register prefix, then check the weighted cursor-zero packet. -/
def inputCode {r : ℕ} (p : List (Jobs.Instruction .exact r)) : Code .exact 1938 :=
  .seq (Realization.inputPrefix frontier pointer bank) ((code p).rename bank)

/-- The first 1,936 input words are precisely the supplied argument vector. -/
theorem inputWords_header {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) (i : Fin 1936) :
    (inputWords head v arcs covers start slice bits).getD i.val 0 = head i := by
  rw [inputWords, rawFrame_words, List.getD_append _ _ _ _ (by
    rw [List.length_ofFn]
    exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),
    List.getElem_ofFn]

/-- A word width for the header and the packet length also supports every physical payload. -/
theorem inputWords_fits {h low r k w m : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool)
    (hEnd : Fits m ((inputWords head v arcs covers start slice bits).length + 1))
    (hHead : ∀ i, Fits m (head i)) :
    InputFits m (inputWords head v arcs covers start slice bits) := by
  refine ⟨hEnd.of_le (Nat.le_add_right ..), fun x hx => ?_⟩
  have hOne : Fits m 1 := hEnd.of_le (by omega)
  rw [inputWords_eq] at hx
  simp only [List.mem_append, List.mem_ofFn, portWords, fixedWords, clipWords] at hx
  rcases hx with ((((((hx | hx) | hx) | hx) | hx) | hx) | hx)
  all_goals
    first
    | obtain ⟨i, rfl⟩ := hx; exact hHead i
    | obtain ⟨i, rfl⟩ := hx; exact hOne.of_le (Bool.toNat_le _)

/-- The weighted verifier's register template depends on geometry and the fetch parameters. -/
theorem initial_regs_with {h w : ℕ} (dispatch : Backend) (v : Position h)
    (low t r k base fixedAt tape : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (mem mem' : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238)
    (memoryScratch : Data 89) :
    (initialWith dispatch v low t r k base fixedAt tape advice mem
      offsetScratch columnScratch eventScratch memoryScratch).regs =
    (initialWith dispatch v low t r k base fixedAt tape advice mem'
      offsetScratch columnScratch eventScratch memoryScratch).regs := by
  rfl

private theorem initial_regs {h w : ℕ} (v : Position h) (low t r k base fixedAt tape : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (mem mem' : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238)
    (memoryScratch : Data 89) :
    (initial v low t r k base fixedAt tape advice mem
      offsetScratch columnScratch eventScratch memoryScratch).regs =
    (initial v low t r k base fixedAt tape advice mem'
      offsetScratch columnScratch eventScratch memoryScratch).regs := by
  simpa only [initialWith_embedded] using initial_regs_with
    (Backend.embedded ([] : List (Jobs.Instruction .exact 0))) v low t r k base fixedAt tape
      advice mem mem' offsetScratch columnScratch eventScratch memoryScratch

/-- Actual startup from zero registers on the fully serialized descriptor packet.
The address and word-fit premises concern only the written prefix and declared dimensions. -/
theorem inputCode_exec {h low t r k w m : ℕ} (v : Position h) (hv : v.1.val = 0)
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
    Fits m (fixedAt + 2 * (h + low)) → Fits m (words.length + 1) →
    (∀ i, Fits m (head i)) → Fits m (2 ^ (h + low)) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Chronological.Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    (∀ ins ∈ p, Chronological.Fetch.FitsFields m (fields (some ins))) →
    ∃ y, ExecWithin m (inputCode p) (Data.init words) y
        (3877 + inputTicks v low t r k w advice.length p.length) ∧
      y.mem = (Data.init words : Data 1938).mem ∧ y.regs inputVerdict ≤ 1 ∧
      y.regs inputVerdict = (Clock.physicalNetwork (Clock.literals h low t advice)
        (Clock.length_literals advice cover) cmp control alu p start BucketTerminal.haltOne).tensor
          v bits := by
  intro slice fixedAt tape head words room packet hHead timeFit rFit kFit wFit budget twoFit
    smallFit fieldFit
  let mem := (Data.init words : Data 1936).mem
  let x := initial v low t r k inputBase fixedAt tape advice mem
    offsetScratch columnScratch eventScratch memoryScratch
  have hLength : 1936 ≤ words.length := by
    unfold words
    rw [inputWords, rawFrame_words, List.length_append, List.length_ofFn]
    exact Nat.le_add_right ..
  have hInput := inputWords_fits head v arcs covers start slice bits packet hHead
  have regs (i : Fin 1936) : x.regs i = words.getD i.val 0 := by
    rw [inputWords_header]
    exact congrFun (initial_regs v low t r k inputBase fixedAt tape advice (fun _ => 0) mem
      offsetScratch columnScratch eventScratch memoryScratch).symm i
  have memory : x.mem = mem := BucketReplay.initial_mem v low t r k inputBase fixedAt tape
    advice mem offsetScratch columnScratch eventScratch
  obtain ⟨y, hy, hym, hyb, hyv⟩ := exec_from_descriptor v hv cmp control alu p advice cover dense
    start arcs covers offsetScratch columnScratch eventScratch memoryScratch bits room packet
      timeFit rFit kFit wFit budget twoFit smallFit fieldFit
  obtain ⟨out, run, view⟩ := hy.with_inputPrefix words hInput hLength packet regs memory
  have hOut : out.regs inputVerdict = y.regs verdict := congrFun (congrArg Data.regs view) verdict
  exact ⟨out, run, (congrArg Data.mem view).trans hym, hOut.symm ▸ hyb, hOut.trans hyv⟩

/-- Fit of the opcode words and header is enough for the entire serialized input. -/
theorem inputWords_program_fits {h low r k w m : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) (p : List (Jobs.Instruction .exact r)) :
    let payload := inputWords head v arcs covers start slice bits
    let words := payload ++ ProgramTape.words p
    Fits m (words.length + 1) → (∀ i, Fits m (head i)) →
    (∀ ins ∈ p, FitsFields m (fields (some ins))) → InputFits m words := by
  intro payload words hEnd hHead hFields
  have hPayloadEnd : Fits m (payload.length + 1) :=
    hEnd.of_le (by simp only [words, List.length_append]; omega)
  have hPayload := inputWords_fits head v arcs covers start slice bits hPayloadEnd hHead
  have hProgram := ProgramTape.words_fit p
    (hEnd.of_le (by simp only [words, List.length_append, ProgramTape.words_length]; omega))
    hFields
  exact ⟨hEnd.of_le (Nat.le_add_right ..), fun n hn => (List.mem_append.mp hn).elim
    (hPayload.2 n) (hProgram.2 n)⟩

/-- One native input loader and one weighted verifier for all serialized programs. -/
def serializedInputCode : Code .exact 1938 :=
  .seq (Realization.inputPrefix frontier pointer bank) (serializedCode.rename bank)

/-- Start the fixed serialized-program verifier from ordinary input memory and zero registers. -/
theorem serializedInputCode_exec {h low t r k w m : ℕ} (v : Position h) (hv : v.1.val = 0)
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
    Fits m (fixedAt + 2 * (h + low)) → Fits m (words.length + 1) →
    (∀ i, Fits m (head i)) → Fits m (2 ^ (h + low)) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Chronological.Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    (∀ ins ∈ p, FitsFields m (fields (some ins))) →
    ∃ y, ExecWithin m serializedInputCode (Data.init words) y
        (3877 + serializedTicks v low t r k w advice.length) ∧
      y.mem = (Data.init words : Data 1938).mem ∧ y.regs inputVerdict ≤ 1 ∧
      y.regs inputVerdict = (Clock.physicalNetwork (Clock.literals h low t advice)
        (Clock.length_literals advice cover) cmp control alu p start BucketTerminal.haltOne).tensor
          v bits := by
  intro slice fixedAt tape L dispatch head payload words room packet hHead timeFit rFit kFit
    wFit budget twoFit smallFit hFields
  let mem := (Data.init words : Data 1936).mem
  let x := initialWith dispatch v low t r k inputBase fixedAt tape advice mem
    offsetScratch columnScratch eventScratch memoryScratch
  have hLengthPayload : 1936 ≤ payload.length := by
    unfold payload
    rw [inputWords, rawFrame_words, List.length_append, List.length_ofFn]
    exact Nat.le_add_right ..
  have hLength : 1936 ≤ words.length := by
    rw [List.length_append]
    exact hLengthPayload.trans (Nat.le_add_right ..)
  have hInputs := inputWords_program_fits head v arcs covers start slice bits p packet hHead hFields
  have regs (i : Fin 1936) : x.regs i = words.getD i.val 0 := by
    rw [List.getD_append _ _ _ _ (i.isLt.trans_le hLengthPayload), inputWords_header]
    exact congrFun (initial_regs_with dispatch v low t r k inputBase fixedAt tape advice
      (fun _ => 0) mem offsetScratch columnScratch eventScratch memoryScratch).symm i
  have memory : x.mem = mem := BucketReplay.initial_mem_with dispatch v low t r k inputBase
    fixedAt tape advice mem offsetScratch columnScratch eventScratch
  obtain ⟨y, hy, hym, hyb, hyv⟩ := serialized_exec v hv cmp control alu p advice cover dense
    start arcs covers offsetScratch columnScratch eventScratch memoryScratch bits room packet
      timeFit rFit kFit wFit budget twoFit smallFit
  obtain ⟨out, run, view⟩ := hy.with_inputPrefix words hInputs hLength packet regs memory
  have hOut : out.regs inputVerdict = y.regs verdict := congrFun (congrArg Data.regs view) verdict
  exact ⟨out, run, (congrArg Data.mem view).trans hym, hOut.symm ▸ hyb, hOut.trans hyv⟩

/-- The flat processor halts with the serialized weighted verifier's verdict. -/
def serializedProcessor : WordRAM.Program .exact 1938 :=
  serializedInputCode.program inputVerdict

/-- The final halt costs one additional native instruction. -/
theorem serializedProcessor_exec {m T : ℕ} (words : List ℕ) (y : Data 1938)
    (hRun : ExecWithin m serializedInputCode (Data.init words) y T) :
    ∃ t ≤ T + 1, Executes m serializedProcessor (.init words) (y.regs inputVerdict) t := by
  obtain ⟨t, hle, ht⟩ := hRun
  exact ⟨t + 1, Nat.add_le_add_right hle _, ht.executes inputVerdict⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
