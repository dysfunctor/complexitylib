/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOffsetSweep
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnReplay

/-!
# Native chronological offset sweep for a successor column

One fixed program checks a physical successor column at every occupied terminal
offset. Each active offset uses the actual predecessor and current row addresses
and repeats the complete datapath in a resettable register bank.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.OffsetSweep

open Layers Clock RowAdjacency Circuits Circuits.Boolean

/-- The executable offset sweep for one native successor column. -/
def columnCode {r : ℕ} (p : List (Jobs.Instruction .exact r)) : Code .exact (4 + 267 + 267) :=
  code (ColumnReplay.step p) (0 : Fin 267) ColumnReplay.verdict

/-- The physical start image retains the selected column and the original row memory. -/
def columnInitial {r : ℕ} (L : Layout) (low k w : ℕ) (c : Column r)
    (mem : ℕ → ℕ) (scratch : Data 267) : Data (4 + 267 + 267) :=
  initial (2 ^ low) (ColumnReplay.stepInitial L 0 k w c mem) scratch

/-- Run the complete column sweep using the selected executable instruction fetch. -/
def columnCodeWith (lookup : Code .exact 7) : Code .exact (4 + 267 + 267) :=
  code (ColumnReplay.stepWith lookup) (0 : Fin 267) ColumnReplay.verdict

/-- Initialize the reset template with the runtime instruction tape arguments. -/
def columnInitialWith {r : ℕ} (dispatch : Fetch.Backend) (L : Layout) (low k w : ℕ) (c : Column r)
    (mem : ℕ → ℕ) (scratch : Data 267) : Data (4 + 267 + 267) :=
  initial (2 ^ low) (ColumnReplay.stepInitialWith dispatch L 0 k w c mem) scratch

/-- Embedded dispatch gives the original sweep code. -/
theorem columnCodeWith_embedded {r : ℕ} (p : List (Jobs.Instruction .exact r)) :
    columnCodeWith (Fetch.Backend.embedded p).program = columnCode p := by
  simp only [columnCodeWith, columnCode, ColumnReplay.stepWith_embedded]

/-- Embedded dispatch gives the original sweep's register template. -/
theorem columnInitialWith_embedded {q r : ℕ} (p : List (Jobs.Instruction .exact q))
    (L : Layout) (low k w : ℕ) (c : Column r) (mem : ℕ → ℕ) (scratch : Data 267) :
    columnInitialWith (Fetch.Backend.embedded p) L low k w c mem scratch =
      columnInitial L low k w c mem scratch := by
  simp only [columnInitialWith, columnInitial, ColumnReplay.stepInitialWith_embedded]

/-- At each active offset, the exact Boolean circuit equation for the selected physical
successor column holds precisely when the fixed native sweep accepts. -/
theorem column_exec_with {h low r k w base m : ℕ} (dispatch : Fetch.Backend) (cmp : Family)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (c : Column r) (v : Position h)
    (fixedAt pre ticks : ℕ) (start : Row r k) (mem : ℕ → ℕ) (scratch : Data 267)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let perOffset := 110 * k + 3 * dispatch.ticks + 11 * (w + 1)
    Fits m (2 ^ low) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    (∀ o : Offset low, Fits m (L.origin + o.val) ∧ Fits m (L.previous o.val + (r + 2) * k) ∧
      Fits m (L.current o.val + tickWidth r k w)) →
    (∀ b i, mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (packedRow start j).toNat) →
    dispatch.Sound m p mem →
    ∃ y, ExecWithin m (columnCodeWith dispatch.program)
        (columnInitialWith dispatch L low k w c mem scratch) y
        (2 ^ low * (perOffset + 533) + 2) ∧
      y.mem = mem ∧ y.regs (verdict 267) ≤ 1 ∧ (y.regs (verdict 267) = 1 ↔ ∀ o : Offset low,
        let before := predecessorTick v pre start out inc o
        let now := terminalTick v out o
        let z := clockSignals control alu w p (readRow (rowPart before)) (slotPart now)
        L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop →
          (cmp.circuitry r k).eval interpretation
            (encode k (RowAdjacency.input z.action z.current z.arithmetic z.fault c
              (rowPart now c).val)) 0 = true) := by
  intro L P perOffset hN hR hk hw hBudget hK h13 hRoom ho hi hf sound
  let valid (o : Offset low) : Prop :=
    let before := predecessorTick v pre start out inc o
    let now := terminalTick v out o
    let z := clockSignals control alu w p (readRow (rowPart before)) (slotPart now)
    L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop →
      (cmp.circuitry r k).eval interpretation
        (encode k (RowAdjacency.input z.action z.current z.arithmetic z.fault c
          (rowPart now c).val)) 0 = true
  let accept (i : ℕ) : Prop := ∀ hi : i < 2 ^ low, valid ⟨i, hi⟩
  let template := ColumnReplay.stepInitialWith dispatch L 0 k w c mem
  let time := perOffset + 260
  have hMem : template.mem = mem := ColumnReplay.stepInitial_mem_with dispatch L 0 k w c mem
  have hStep (i : ℕ) (hi' : i < 2 ^ low) : ∃ b,
      ExecWithin m (ColumnReplay.stepWith dispatch.program) (template.set 0 i) b time ∧
      b.mem = template.mem ∧ b.regs ColumnReplay.verdict ≤ 1 ∧
      (b.regs ColumnReplay.verdict = 1 ↔ accept i) := by
    let o : Offset low := ⟨i, hi'⟩
    obtain ⟨hAbs, hPrev, hRow⟩ := hRoom o
    obtain ⟨b, hb, hbm, hbb, hbv⟩ := ColumnReplay.step_exec_with (base := base)
      dispatch cmp control alu p c v o fixedAt pre ticks start mem out inc hAbs hR hPrev hRow hk hw
        hBudget hK h13 ho hi hf sound
    refine ⟨b, ?_, hbm.trans hMem.symm, hbb, hbv.trans ?_⟩
    · dsimp only [template]
      rw [ColumnReplay.stepInitial_set_offset_with]
      exact hb
    · change valid o ↔ accept i
      exact ⟨fun h _ => h, fun h => h hi'⟩
  obtain ⟨y, hy, hm, hb, hv⟩ := exec (ColumnReplay.stepWith dispatch.program) (0 : Fin 267)
    ColumnReplay.verdict accept template scratch hN (h13.of_le (by decide : 1 ≤ 13)) hStep
  refine ⟨y, ?_, hm.trans hMem, hb, hv.trans ?_⟩
  · have hTime : time + 267 + 6 = perOffset + 533 := by dsimp only [time]
    simpa only [columnCodeWith, columnInitialWith, hTime] using hy
  · change (∀ i < 2 ^ low, accept i) ↔ ∀ o, valid o
    exact ⟨fun h o => h o.val o.isLt o.isLt, fun h i _ hi' => h ⟨i, hi'⟩⟩
/-- At each active offset, the exact Boolean circuit equation for the selected physical
successor column holds precisely when the fixed native sweep accepts. -/
theorem column_exec {h low r k w base m : ℕ} (cmp : Family)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (c : Column r) (v : Position h)
    (fixedAt pre ticks : ℕ) (start : Row r k) (mem : ℕ → ℕ) (scratch : Data 267)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let perOffset := 110 * k + 9 * p.length + 11 * (w + 1)
    Fits m (2 ^ low) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    (∀ o : Offset low, Fits m (L.origin + o.val) ∧ Fits m (L.previous o.val + (r + 2) * k) ∧
      Fits m (L.current o.val + tickWidth r k w)) →
    (∀ b i, mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (packedRow start j).toNat) →
    (∀ ins ∈ p, Fetch.FitsFields m (fields (some ins))) →
    ∃ y, ExecWithin m (columnCode p) (columnInitial L low k w c mem scratch) y
        (2 ^ low * (perOffset + 545) + 2) ∧
      y.mem = mem ∧ y.regs (verdict 267) ≤ 1 ∧ (y.regs (verdict 267) = 1 ↔ ∀ o : Offset low,
        let before := predecessorTick v pre start out inc o
        let now := terminalTick v out o
        let z := clockSignals control alu w p (readRow (rowPart before)) (slotPart now)
        L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop →
          (cmp.circuitry r k).eval interpretation
            (encode k (RowAdjacency.input z.action z.current z.arithmetic z.fault c
              (rowPart now c).val)) 0 = true) := by
  intro L P perOffset hN hR hk hw hBudget hK h13 hRoom ho hi hf hFits
  obtain ⟨y, hr, hm, hb, hv⟩ := column_exec_with (base := base) (Fetch.Backend.embedded p)
    cmp control alu p c v fixedAt pre ticks start mem scratch out inc
      hN hR hk hw hBudget hK h13 hRoom ho hi hf
        (Fetch.Backend.embedded_sound p mem hFits)
  rw [columnCodeWith_embedded, columnInitialWith_embedded] at hr
  have hTime : 110 * k + 3 * (3 * p.length + 4) + 11 * (w + 1) + 533 = perOffset + 545 := by
    dsimp only [perOffset]
    omega
  simp only [Fetch.Backend.embedded, hTime] at hr
  exact ⟨y, hr, hm, hb, hv⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.OffsetSweep
