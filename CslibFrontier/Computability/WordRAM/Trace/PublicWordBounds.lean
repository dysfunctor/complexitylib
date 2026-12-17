/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PublicTightSize
import all CslibFrontier.Computability.WordRAM.Trace.PublicTightSize
import all CslibFrontier.Computability.WordRAM.Trace.PackedPublicCount
import Mathlib.Data.Nat.Size
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# Public graph allocation and compiler bounds in the admitted native word width

The comparator bus needs at most five extra bits. The explicit word-fit bounds
on clock, advice, and program counters bound both shared sort depths. The graph
allocation, native pair and pin clock, and address bound are all controlled by
the same live-row charge with a fixed polynomial in the word width.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean Jobs PublicWiring OutputBuses PublicControl
open PublicClock PublicBuses RowAdjacency EventOutput PairSweep
open Turing.MultiTapeTM Polynomial

/-- When row counters and the program counter fit a public word, five extra bits suffice
for the chronological comparison bus. -/
theorem busWidth_le_word (r w pc ticks : ℕ) (hr : r ≤ w)
    (hpc : Fits w pc) (ht : Fits w ticks) : busWidth r w pc ticks ≤ w + 5 := by
  have hp : pc < 2 ^ w := hpc
  have htime : ticks < 2 ^ w := ht
  have hreg : r < 2 ^ w := hr.trans_lt Nat.lt_two_pow_self
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos _
  unfold busWidth
  rw [Nat.log2_eq_log_two]
  have hsum : 16 + 2 ^ (w + 1) + r + 1 + pc + ticks < 2 ^ (w + 5) := by
    rw [pow_succ, pow_add]
    norm_num
    omega
  exact Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow (by decide)
    (by omega : 16 + 2 ^ (w + 1) + r + 1 + pc + ticks ≠ 0)).2 hsum)

/-- All logarithmic dimensions controlling the frontend and memory sorter are linear
in the public word width under the addressability conditions. -/
theorem sizeWidth_le_word (r w pc ticks instructions advice : ℕ) (hr : r ≤ w)
    (hpc : Fits w pc) (ht : Fits w ticks) (hi : Fits w instructions) (ha : Fits w advice) :
    sizeWidth r w (busWidth r w pc ticks) ticks instructions advice ≤ 64 * (7 * w + 8) := by
  have hi' : instructions < 2 ^ w := hi
  have ht' : ticks < 2 ^ w := ht
  have ha' : advice < 2 ^ w := ha
  have hb := busWidth_le_word r w pc ticks hr hpc ht
  have hf : pcBits instructions ≤ w := by
    unfold pcBits
    exact (Nat.clog_le_iff_le_pow (by decide)).2 (Nat.succ_le_of_lt hi')
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hf
  have he : Nat.clog 2 (ticks + 2 ^ pcBits instructions) ≤ w + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide)).2
    rw [pow_succ]
    omega
  have hd : Nat.clog 2 (advice + ticks) ≤ w + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide)).2
    rw [pow_succ]
    omega
  have henc : (encNat instructions).length ≤ w := by
    change instructions.bits.length ≤ w
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.2 hi'
  dsimp only [sizeWidth]
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
