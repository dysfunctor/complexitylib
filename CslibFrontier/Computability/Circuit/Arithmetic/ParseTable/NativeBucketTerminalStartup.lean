/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedBucketBody
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedBucketBody
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyNativeWeightedBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketTerminal
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalHeader
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLaunch
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBatcher
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketEvents
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Numeric initialization of the original bucket terminal bank -/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors

open WordRAM WordRAM.RegisterTrace.Compiler Butterfly Butterfly.Layers
open Butterfly.NativeWeightedBucket Butterfly.Clock

private theorem finalCoordinates (h low : ℕ) :
    ((BucketTerminal.last h low).1.val = 2 ^ h - 1) ∧
    ((BucketTerminal.last h low).2.val = 2 ^ low - 1) := by
  let lane : Lane h := ⟨2 ^ h - 1, Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩
  let off : Offset low := ⟨2 ^ low - 1, Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩
  have row : Batcher.row lane off = Clock.finalPos h low := by
    apply Fin.ext
    change 2 ^ low - 1 + 2 ^ low * (2 ^ h - 1) = 2 ^ (h + low) - 1
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, pow_add, Nat.mul_comm (2 ^ h) (2 ^ low)]
    have bound := Nat.le_mul_of_pos_right (2 ^ low) (Nat.two_pow_pos h)
    have positive := Nat.two_pow_pos low
    omega
  have coord : BucketTerminal.last h low = (lane, off) := by
    unfold BucketTerminal.last
    rw [← row, Batcher.coordinates_row]
  rw [coord]
  exact ⟨rfl, rfl⟩

/-- The source and row-stride words needed by the terminal bank are independent of the
candidate. They use the occupied outgoing half of the physical cursor-zero packet. -/
def bucketTerminalSource (h low k w : ℕ) : ℕ :=
  inputBase + (decide (low = 0)).toNat *
    ((SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w))

/-- Numeric inputs shared by the terminal header and its two bounded word readers. -/
def bucketTerminalAddress (t fixedAt rowStart rows stride : ℕ) : ℕ :=
  if t = 0 then fixedAt else rowStart + (rows - 1) * stride

/-- The terminal check uses two adjacent header words and one final-lane guard. -/
def bucketTerminalWords (atWord k flag : ℕ) (j : Fin 19) : ℕ :=
  Fin.addCases
    (fun i : Fin 16 => Fin.addCases ![atWord + k, k, 0, 1, 2, 0, 0, 1]
      ![atWord + k + k, k, 0, 1, 2, 0, 0, 1] i) ![flag, 1, 0] j

/-- The final 19 startup words are exactly this simple numeric terminal row. -/
theorem retainedBucketHead_terminal {h w : ℕ} (t k low : ℕ) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (j : Fin 19) :
    retainedBucketHead t k v advice low (Fin.natAdd 1735 (Fin.natAdd 182 j)) =
      bucketTerminalWords
        (bucketTerminalAddress t (inputFixed h low 115 k w)
          (bucketTerminalSource h low k w) (2 ^ low)
          (tickWidth 115 k w + memoryWidth h low w)) k
        (decide (v.2.val = 2 ^ h - 1)).toNat j := by
  have addr : BucketTerminal.address v low 115 k w inputBase (inputFixed h low 115 k w) t =
      bucketTerminalAddress t (inputFixed h low 115 k w) (bucketTerminalSource h low k w)
        (2 ^ low) (tickWidth 115 k w + memoryWidth h low w) := by
    rw [BucketTerminal.address, bucketTerminalAddress, (finalCoordinates h low).2]
    rfl
  have flag : (decide (v.2 = (BucketTerminal.last h low).1)).toNat =
      (decide (v.2.val = 2 ^ h - 1)).toNat := by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, ← (finalCoordinates h low).1, Fin.val_inj]
  simp only [retainedBucketHead, NativeWeightedBucket.initialWith, BucketLaunch.pair,
    Fin.addCases_right, BucketTerminal.initial, addr, BucketTerminal.headerInput,
    BucketTerminal.controlInput, Chronological.Header.initial, PackedFieldScan.initial,
    bucketTerminalWords, flag]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
