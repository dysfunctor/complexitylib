/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedBucketBody
public import CslibFrontier.Computability.WordRAM.Allocation
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedBucketBody
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyNativeWeightedBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketReplay
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLaunch
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalAllColumns
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnSweep
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOffsetSweep
import all CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryBucket
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Install the zero scratch fields of the original bucket's public head -/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors

open WordRAM WordRAM.RegisterTrace.Compiler Butterfly
open Butterfly.NativeWeightedBucket Butterfly.Chronological

variable {h w : ℕ}

private theorem head_offsetScratch (t k low : ℕ) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (i : Fin 267) :
    retainedBucketHead t k v advice low
      (Fin.castAdd 201 (Fin.natAdd 163 (Fin.castAdd 480
        (Fin.castAdd 544 (Fin.natAdd 4 (Fin.natAdd 6 (Fin.natAdd 271 i))))))) = 0 := by
  simp only [retainedBucketHead, NativeWeightedBucket.initialWith, BucketReplay.initialWith,
    Bucket.initialWith, AllColumns.initialWith, AllColumns.seedWith, OffsetSweep.columnInitialWith,
    OffsetSweep.initial, BucketLaunch.pair, Fin.addCases_left, Fin.addCases_right]

private theorem head_columnScratch (t k low : ℕ) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (i : Fin 544) :
    retainedBucketHead t k v advice low
      (Fin.castAdd 201 (Fin.natAdd 163 (Fin.castAdd 480 (Fin.natAdd 548 i)))) = 0 := by
  simp only [retainedBucketHead, NativeWeightedBucket.initialWith, BucketReplay.initialWith,
    Bucket.initialWith, AllColumns.initialWith, OffsetSweep.initial, BucketLaunch.pair,
    Fin.addCases_left, Fin.addCases_right]

private theorem head_eventScratch (t k low : ℕ) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (i : Fin 238) :
    retainedBucketHead t k v advice low
      (Fin.castAdd 201 (Fin.natAdd 163 (Fin.natAdd 1092 (Fin.natAdd 242 i)))) = 0 := by
  simp only [retainedBucketHead, NativeWeightedBucket.initialWith, BucketReplay.initialWith,
    Bucket.initialWith, OffsetSweep.eventInitialWith, OffsetSweep.initial, BucketLaunch.pair,
    Fin.addCases_left, Fin.addCases_right]

private theorem head_memoryScratch (t k low : ℕ) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (i : Fin 89) :
    retainedBucketHead t k v advice low
      (Fin.natAdd 1735 (Fin.castAdd 19 (Fin.natAdd 93 i))) = 0 := by
  simp only [retainedBucketHead, NativeWeightedBucket.initialWith, SortedMemoryBucket.initial,
    OffsetSweep.initial, BucketLaunch.pair, Fin.addCases_left, Fin.addCases_right]

/-- The exact reset work bands of the public head. The adjacent column/offset bands
form one interval in the physical layout. -/
def BucketHeadScratch (offset : ℕ) : Prop :=
  (444 ≤ offset ∧ offset < 1255) ∨ (1497 ≤ offset ∧ offset < 1735) ∨
    (1828 ≤ offset ∧ offset < 1917)

/-- The original bucket initializer uses zero in all 1,138 scratch slots. -/
theorem retainedBucketHead_scratch (t k low : ℕ) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (j : Fin 1936)
    (band : BucketHeadScratch j.val) : retainedBucketHead t k v advice low j = 0 := by
  rcases band with ⟨lo, hi⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩
  · by_cases lowBand : j.val < 711
    · let i : Fin 267 := ⟨j.val - 444, by omega⟩
      convert head_offsetScratch t k low v advice i using 2
      exact Fin.ext (by change j.val = 163 + (4 + (6 + (271 + i.val))); dsimp [i]; omega)
    · let i : Fin 544 := ⟨j.val - 711, by omega⟩
      convert head_columnScratch t k low v advice i using 2
      exact Fin.ext (by change j.val = 163 + (548 + i.val); dsimp [i]; omega)
  · let i : Fin 238 := ⟨j.val - 1497, by omega⟩
    convert head_eventScratch t k low v advice i using 2
    exact Fin.ext (by change j.val = 163 + (1092 + (242 + i.val)); dsimp [i]; omega)
  · let i : Fin 89 := ⟨j.val - 1828, by omega⟩
    convert head_memoryScratch t k low v advice i using 2
    exact Fin.ext (by change j.val = 1735 + (93 + i.val); dsimp [i]; omega)

private def bandPrefix (first len : ℕ) : Code .exact 5 :=
  .seq (.op (.const 1 first)) <|
    .seq (.op (.exactBin .add 1 0 1)) <|
    .seq (.op (.const 2 (first + len))) (.op (.exactBin .add 2 0 2))

private def clearBody : Code .exact 5 :=
  .seq (.op (.store 1 3)) (.op (.exactBin .add 1 1 4))

private def clearBand (first len : ℕ) : Code .exact 5 :=
  .seq (bandPrefix first len) (.loop (.lt 1 2) clearBody)

/-- Clear the three fixed scratch bands of the public head, in place. -/
def bucketHeadScratchCode : Code .exact 5 :=
  .seq (clearBand 444 811) (.seq (clearBand 1497 238) (clearBand 1828 89))

/-- Only the destination base varies across original owners. -/
def bucketHeadScratchInitial (head : ℕ) (mem : ℕ → ℕ) : Data 5 :=
  ⟨![head, 0, 0, 0, 1], mem⟩

private theorem clearBand_exec {width : ℕ} (first len : ℕ) (x : Data 5)
    (hZero : x.regs 3 = 0) (hOne : x.regs 4 = 1)
    (hEnd : Fits width (x.regs 0 + (first + len))) :
    ∃ y, Exec width (clearBand first len) x y (4 * len + 6) ∧
      y.mem = clear x.mem (x.regs 0 + first) len ∧
      y.regs 0 = x.regs 0 ∧ y.regs 3 = 0 ∧ y.regs 4 = 1 := by
  let start := x.regs 0 + first
  let stop := start + len
  let a := (x.set 1 start).set 2 stop
  have firstFit : Fits width first := hEnd.of_le (by omega)
  have lenFit : Fits width (first + len) := hEnd.of_le (by omega)
  have startFit : Fits width start := hEnd.of_le (by dsimp [start]; omega)
  have stopFit : Fits width stop := by simpa only [stop, start, Nat.add_assoc] using hEnd
  have prefixRun : Exec width (bandPrefix first len) x a 4 := by
    wram_exec [bandPrefix, firstFit, lenFit, startFit, hEnd]
    rw [Data.set_set, Data.set_set]
    simp only [a, start, stop, Nat.add_assoc]
  let xs (i : ℕ) : Data 5 := ⟨Function.update a.regs 1 (start + i), clear x.mem start i⟩
  have initial : xs 0 = a := by
    apply Data.ext
    · funext j
      fin_cases j <;> simp [xs, a]
    · simp [xs, a]
  have bodyRun (i : ℕ) (hi : i < len) : Exec width clearBody (xs i) (xs (i + 1)) 2 := by
    have cur : (xs i).regs 1 = start + i := by simp [xs]
    have zero : (xs i).regs 3 = 0 := by
      simpa only [xs, a, Data.set_regs, Function.update_of_ne (by decide : (3 : Fin 5) ≠ 1),
        Function.update_of_ne (by decide : (3 : Fin 5) ≠ 2)] using hZero
    have one : (xs i).regs 4 = 1 := by
      simpa only [xs, a, Data.set_regs, Function.update_of_ne (by decide : (4 : Fin 5) ≠ 1),
        Function.update_of_ne (by decide : (4 : Fin 5) ≠ 2)] using hOne
    have fit : Fits width (start + i + 1) := stopFit.of_le (by dsimp [stop]; omega)
    wram_exec [clearBody, cur, zero, one, fit]
    apply Data.ext
    · simp only [xs, Data.set_regs, Data.write_regs, Function.update_idem, Nat.add_assoc]
    · simp only [xs, Data.set_mem, Data.write_mem, clear_succ]
  have guard (i : ℕ) : (Cond.lt (1 : Fin 5) 2).Holds (xs i) ↔ i < len := by
    change (xs i).regs 1 < (xs i).regs 2 ↔ _
    simp [xs, a, stop]
  have loopRun := Exec.loop xs len 2 (fun i hi => (guard i).mpr hi)
    (fun h => (Nat.lt_irrefl len) ((guard len).mp h)) bodyRun
  rw [initial] at loopRun
  have run := prefixRun.seq loopRun
  refine ⟨xs len, ?_, rfl, ?_, ?_, ?_⟩
  · simpa only [clearBand, Nat.mul_comm, Nat.add_assoc, Nat.add_comm 4] using run
  · simp [xs, a]
  · simpa only [xs, a, Data.set_regs, Function.update_of_ne (by decide : (3 : Fin 5) ≠ 1),
      Function.update_of_ne (by decide : (3 : Fin 5) ≠ 2)] using hZero
  · simpa only [xs, a, Data.set_regs, Function.update_of_ne (by decide : (4 : Fin 5) ≠ 1),
      Function.update_of_ne (by decide : (4 : Fin 5) ≠ 2)] using hOne

/-- Native initialization of the 1,138 scratch entries of the actual bucket head.
It takes 4,570 instructions and leaves every other cell unchanged. -/
theorem bucketHeadScratch_exec {width : ℕ} (head : ℕ) (mem : ℕ → ℕ)
    (room : Fits width (head + 1936)) :
    ∃ y, Exec width bucketHeadScratchCode (bucketHeadScratchInitial head mem) y 4570 ∧
      (∀ j, BucketHeadScratch j → y.mem (head + j) = 0) ∧
      (∀ i, (∀ j, i = head + j → ¬ BucketHeadScratch j) → y.mem i = mem i) := by
  let x := bucketHeadScratchInitial head mem
  have firstFit : Fits width (x.regs 0 + (444 + 811)) := room.of_le (Nat.add_le_add_left
    (by decide : 444 + 811 ≤ 1936) head)
  obtain ⟨a, ha, am, aHead, aZero, aOne⟩ := clearBand_exec 444 811 x rfl rfl firstFit
  have secondFit : Fits width (a.regs 0 + (1497 + 238)) := by
    rw [aHead]
    exact room.of_le (Nat.add_le_add_left (by decide : 1497 + 238 ≤ 1936) head)
  obtain ⟨b, hb, bm, bHead, bZero, bOne⟩ := clearBand_exec 1497 238 a aZero aOne secondFit
  have thirdFit : Fits width (b.regs 0 + (1828 + 89)) := by
    rw [bHead, aHead]
    exact room.of_le (Nat.add_le_add_left (by decide : 1828 + 89 ≤ 1936) head)
  obtain ⟨y, hy, ym, _, _, _⟩ := clearBand_exec 1828 89 b bZero bOne thirdFit
  have written : y.mem =
      clear (clear (clear mem (head + 444) 811) (head + 1497) 238) (head + 1828) 89 := by
    rw [ym, bm, am, bHead, aHead]
    rfl
  refine ⟨y, ha.seq (hb.seq hy), ?_, ?_⟩
  · intro j band
    rw [written]
    rcases band with ⟨lo, hi⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩
    · rw [clear_of_not_owns, clear_of_not_owns, clear_of_owns]
      all_goals simp only [Block.Owns]; omega
    · rw [clear_of_not_owns, clear_of_owns]
      all_goals simp only [Block.Owns]; omega
    · apply clear_of_owns
      simp only [Block.Owns]
      omega
  · intro i outside
    rw [written]
    have unchanged {first len : ℕ}
        (inside : ∀ j, first ≤ j → j < first + len → BucketHeadScratch j) :
        ¬ (Block.mk (head + first) len).Owns i := by
      intro owns
      change head + first ≤ i ∧ i < head + first + len at owns
      have eq : i = head + (i - head) := by omega
      exact outside (i - head) eq (inside _ (by omega) (by omega))
    rw [clear_of_not_owns (unchanged fun j lo hi => Or.inr (Or.inr ⟨lo, hi⟩)),
      clear_of_not_owns (unchanged fun j lo hi => Or.inr (Or.inl ⟨lo, hi⟩)),
      clear_of_not_owns (unchanged fun j lo hi => Or.inl ⟨lo, hi⟩)]

/-- Every generated word agrees with the head consumed by the cursor-zero body serializer. -/
theorem bucketHeadScratch_install {width : ℕ} (t k low : ℕ) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (head : ℕ) (mem : ℕ → ℕ)
    (room : Fits width (head + 1936)) :
    ∃ y, Exec width bucketHeadScratchCode (bucketHeadScratchInitial head mem) y 4570 ∧
      (∀ j : Fin 1936, BucketHeadScratch j.val →
        y.mem (head + j.val) = retainedBucketHead t k v advice low j) ∧
      (∀ i, (∀ j, i = head + j → ¬ BucketHeadScratch j) → y.mem i = mem i) := by
  obtain ⟨y, exec, initialized, frame⟩ := bucketHeadScratch_exec head mem room
  exact ⟨y, exec, fun j band => (initialized j band).trans
    (retainedBucketHead_scratch t k low v advice j band).symm, frame⟩

/-- The body writer's full head image follows from the smaller image on the live fields
and the native scratch initialization. -/
theorem bucketHeadScratch_complete {width : ℕ} (t k low : ℕ) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (head : ℕ) (mem : ℕ → ℕ)
    (room : Fits width (head + 1936))
    (live : ∀ j : Fin 1936, ¬ BucketHeadScratch j.val →
      mem (head + j.val) = retainedBucketHead t k v advice low j) :
    ∃ y, Exec width bucketHeadScratchCode (bucketHeadScratchInitial head mem) y 4570 ∧
      (∀ j : Fin 1936, y.mem (head + j.val) = retainedBucketHead t k v advice low j) ∧
      (∀ i, (∀ j, i = head + j → ¬ BucketHeadScratch j) → y.mem i = mem i) := by
  obtain ⟨y, exec, initialized, frame⟩ := bucketHeadScratch_install t k low v advice head mem room
  refine ⟨y, exec, fun j => ?_, frame⟩
  by_cases band : BucketHeadScratch j.val
  · exact initialized j band
  · apply Eq.trans (frame _ ?_) (live j band)
    intro i hi
    have eq : i = j.val := by omega
    simpa only [eq] using band

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
