/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses

/-!
# Tests for `BigO.RadixSort` and `Complexity.StreamPasses`

Concrete `decide` and boundary checks for bit-vector radix sort, mask enumeration, even/odd
deinterleaving, `pairAdjacent`, streaming count emission, and batched gather.
-/

namespace CslibFrontierTests.RadixSort

open Cslib Turing.MultiTapeTM

example : evalBits 3 [true, false, true] = 5 := by decide

example :
    radixSortLSB 2 [([true, false], "b"), ([false, false], "a"), ([true, false], "b2")] =
      [([false, false], "a"), ([true, false], "b"), ([true, false], "b2")] := by
  decide

example :
    allMasks 2 = [[false, false], [true, false], [false, true], [true, true]] := by
  decide

example : streamEvens ([] : List ℕ) = [] ∧ streamEvens [7] = [7] ∧
    streamEvens [1, 2, 3, 4] = [1, 3] ∧ streamEvens [10, 11, 12, 13, 14] = [10, 12, 14] := by
  decide

example : odds [10, 11, 12, 13, 14] = [11, 13] := by decide

example : pairAdjacent (· + ·) ([] : List ℕ) = [] ∧ pairAdjacent (· + ·) [7] = [] ∧
    pairAdjacent (· + ·) [1, 2, 3, 4] = [3, 7] ∧ pairAdjacent (· + ·) [1, 2, 3, 4, 5] = [3, 7] := by
  decide

example :
    countEmitted 0 [([false], false), ([false], false), ([false], true), ([true], true)] =
      [2, 0] := by
  decide

example :
    gatherByKey 2 99 [(2, 20), (0, 10)] [2, 1, 2, 3] = [20, 99, 20, 99] := by
  rw [gatherByKey_eq 2 99 [(2, 20), (0, 10)] [2, 1, 2, 3] (by decide) (by decide) (by decide)]
  decide

example :
    gatherByIndex 2 99 [10, 20, 30] [2, 3, 0, 2] = [30, 99, 10, 30] := by
  rw [gatherByIndex_eq 2 99 [10, 20, 30] [2, 3, 0, 2] (by decide) (by decide)]
  decide

example :
    ComputableInOWithOutput.frameCountT.q₀ = false ∧
      ComputableInOWithOutput.frameCountT.step false true = (true, []) ∧
      ComputableInOWithOutput.frameCountT.step false false = (false, [true]) ∧
      ComputableInOWithOutput.frameCountT.step true false = (false, []) ∧
      ComputableInOWithOutput.frameCountT.final false = [] := by
  decide

example :
    ComputableInOWithOutput.frameCountT.run false
      (delimit [true, false] ++ [false]) = [true, true] := by
  rw [ComputableInOWithOutput.frameCountT_run_frame]
  decide

end CslibFrontierTests.RadixSort
