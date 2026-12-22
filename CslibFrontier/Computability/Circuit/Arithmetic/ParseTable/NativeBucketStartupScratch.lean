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
  on_goal 1 => by_cases lowBand : j.val < 711
  on_goal 1 => rw [show j = Fin.castAdd 201 (Fin.natAdd 163 (Fin.castAdd 480 (Fin.castAdd 544
      (Fin.natAdd 4 (Fin.natAdd 6 (Fin.natAdd 271 (⟨j.val - 444, by omega⟩ : Fin 267))))))) from
    Fin.ext (show j.val = 163 + (4 + (6 + (271 + (j.val - 444)))) by omega)]
  on_goal 2 => rw [show j = Fin.castAdd 201 (Fin.natAdd 163 (Fin.castAdd 480
      (Fin.natAdd 548 (⟨j.val - 711, by omega⟩ : Fin 544)))) from
    Fin.ext (show j.val = 163 + (548 + (j.val - 711)) by omega)]
  on_goal 3 => rw [show j = Fin.castAdd 201 (Fin.natAdd 163 (Fin.natAdd 1092
      (Fin.natAdd 242 (⟨j.val - 1497, by omega⟩ : Fin 238)))) from
    Fin.ext (show j.val = 163 + (1092 + (242 + (j.val - 1497))) by omega)]
  on_goal 4 => rw [show j = Fin.natAdd 1735 (Fin.castAdd 19
      (Fin.natAdd 93 (⟨j.val - 1828, by omega⟩ : Fin 89))) from
    Fin.ext (show j.val = 1735 + (93 + (j.val - 1828)) by omega)]
  all_goals simp only [retainedBucketHead, NativeWeightedBucket.initialWith,
    BucketReplay.initialWith, Bucket.initialWith, AllColumns.initialWith, AllColumns.seedWith,
    OffsetSweep.columnInitialWith, OffsetSweep.eventInitialWith, OffsetSweep.initial,
    SortedMemoryBucket.initial, BucketLaunch.pair, Fin.addCases_left, Fin.addCases_right]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
