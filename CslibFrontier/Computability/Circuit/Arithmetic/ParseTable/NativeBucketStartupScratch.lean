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

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
