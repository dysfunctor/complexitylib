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

/-- With all actual description and clock indices fitting one native word, the Section 14
canonical allocation has a fixed polynomial charge per live row in that word width alone. -/
theorem exists_publicAllocation_word (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) :
    ∃ Q : Polynomial ℕ, ∀ {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ)
      (s : Registers r) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
      (description width : ℕ), 0 < w → 24 ≤ width → r ≤ w → Fits w s.pc → Fits w t →
      Fits w p.length → Fits w advice.length → p.length + advice.length ≤ description →
      packedProcessorCount (graphCircuit emit addr sel cmp family alu w p t s advice)
        w width t * width ≤ (t + description + 1) * Q.eval w + 49 * width := by
  obtain ⟨P, hP⟩ := exists_publicAllocation_poly emit addr sel cmp family alu
  refine ⟨P.comp (C 960 * X), fun {r} w p t s advice desc width hpos hn hr hp ht hi ha hdesc => ?_⟩
  let k := busWidth r w s.pc t
  have hb := sizeWidth_le_word r w s.pc t p.length advice.length hr hp ht hi ha
  have hz : sizeWidth r w k t p.length advice.length ≤ 960 * w := by
    apply hb.trans
    omega
  have he := P.monotone_eval hz
  have hrows : t + p.length + advice.length + 1 ≤ t + desc + 1 := by omega
  have hf := hP w p t s advice width hn
  rw [eval_comp, eval_mul, eval_C, eval_X]
  exact hf.trans (Nat.add_le_add_right (Nat.mul_le_mul hrows he) _)

open scoped Nat in
private theorem dimensions_le_allocated {inputs outputs : ℕ} (c : Circuit signature inputs outputs)
    (w width t : ℕ) (hw : 24 ≤ width) :
    inputs + c.size + outputs ≤ packedProcessorCount c w width t * width := by
  let V := inputs + c.size + outputs + (orderedConsumers c).length
  let cap := width / 24
  let checkers := V ⌈/⌉ cap
  have hcap : 0 < cap := by dsimp only [cap]; omega
  have h := le_smul_ceilDiv hcap (b := V)
  have hv : V ≤ checkers * cap := by simpa only [Nat.nsmul_eq_mul, Nat.mul_comm] using h
  calc
    _ ≤ V := Nat.le_add_right ..
    _ ≤ checkers * cap := hv
    _ ≤ checkers * width := Nat.mul_le_mul_left _ (Nat.div_le_self ..)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right checkers (processorCount w width t))

/-- The native pair and pin generation clock and address bound are charged to the same live-row
polynomial allocation. This exposes the exact word-fit inequality for the compiler scratch. -/
theorem exists_publicCompiler_word (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) :
    ∃ Q : Polynomial ℕ, ∀ {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ)
      (s : Registers r) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
      (description width base : ℕ), 0 < w → 24 ≤ width → r ≤ w → Fits w s.pc → Fits w t →
      Fits w p.length → Fits w advice.length → p.length + advice.length ≤ description →
      let c := graphCircuit emit addr sel cmp family alu w p t s advice
      let charge := (t + description + 1) * Q.eval w + 49 * width
      packedProcessorCount c w width t * width ≤ charge ∧
        nativeClock c base ≤ 615 * charge + 12 ∧
        nativeAddressBound c base width ≤ base + 177 * charge + 47 * width + 2 := by
  obtain ⟨Q, hQ⟩ := exists_publicAllocation_word emit addr sel cmp family alu
  refine ⟨Q, fun {r} w p t s advice description width base hpos hn hr hp ht hi ha hdesc => ?_⟩
  let c := graphCircuit emit addr sel cmp family alu w p t s advice
  have hbudget := hQ w p t s advice description width hpos hn hr hp ht hi ha hdesc
  have hd := (dimensions_le_allocated c w width t hn).trans hbudget
  refine ⟨hbudget, (nativeClock_le c base).trans ?_,
    (nativeAddressBound_le c base width hn).trans ?_⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left 615 hd) 12
  · exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left 177 hd) base) (47 * width)) 2

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
