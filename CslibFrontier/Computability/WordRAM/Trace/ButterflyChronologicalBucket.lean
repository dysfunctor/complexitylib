/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalAllColumns
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalAllColumns
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOffsetSweep
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyClock

/-!
# Native verification of a chronological butterfly bucket

The successor and event traversals check the same chronological window,
including the start row and the incoming carry. Their single verdict equals
the corresponding local clock predicate on the physical packet.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Bucket

open Layers Clock RowAdjacency

/-- A fixed native program checks every occupied chronological successor and event. -/
def code {r : ℕ} (p : List (Jobs.Instruction .exact r)) : Code .exact 1572 :=
  BucketLaunch.both (AllColumns.code p) (OffsetSweep.eventCode p)
    AllColumns.verdict (OffsetSweep.verdict 238)

/-- The parsed packet and fixed row are read from the same memory in both traversals. -/
def initial (L : Layout) (low r k w : ℕ) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238) : Data 1572 :=
  BucketLaunch.pair (AllColumns.initial L low r k w mem offsetScratch columnScratch)
    (OffsetSweep.eventInitial L low r k w mem eventScratch)

/-- Check successors and events with the selected executable instruction fetch. -/
def codeWith (lookup : Code .exact 7) : Code .exact 1572 :=
  BucketLaunch.both (AllColumns.codeWith lookup) (OffsetSweep.eventCodeWith lookup)
    AllColumns.verdict (OffsetSweep.verdict 238)

/-- Both chronological traversals share the same read-only program tape. -/
def initialWith (dispatch : Fetch.Backend) (L : Layout) (low r k w : ℕ) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238) : Data 1572 :=
  BucketLaunch.pair (AllColumns.initialWith dispatch L low r k w mem offsetScratch columnScratch)
    (OffsetSweep.eventInitialWith dispatch L low r k w mem eventScratch)

/-- Embedded dispatch gives the original chronological bucket code. -/
theorem codeWith_embedded {r : ℕ} (p : List (Jobs.Instruction .exact r)) :
    codeWith (Fetch.Backend.embedded p).program = code p := by
  simp only [codeWith, code, AllColumns.codeWith_embedded, OffsetSweep.eventCodeWith_embedded]

/-- Embedded dispatch gives the original chronological bucket template. -/
theorem initialWith_embedded {q : ℕ} (p : List (Jobs.Instruction .exact q)) (L : Layout)
    (low r k w : ℕ) (mem : ℕ → ℕ) (offsetScratch : Data 267) (columnScratch : Data 544)
    (eventScratch : Data 238) :
    initialWith (Fetch.Backend.embedded p) L low r k w mem offsetScratch columnScratch
      eventScratch = initial L low r k w mem offsetScratch columnScratch eventScratch := by
  simp only [initialWith, initial, AllColumns.initialWith_embedded,
    OffsetSweep.eventInitialWith_embedded]

/-- Single verdict for the whole chronological bucket. -/
abbrev verdict : Fin 1572 := Fin.natAdd 1092 (OffsetSweep.verdict 238)

/-- Decode the incoming predecessor on exactly the carry port selected by the network. -/
noncomputable def edge {h low r k w : ℕ} (v : Position h)
    (inc : Bool → Port h low r k w → Bool) : Option (BitString (tickWidth r k w)) :=
  let mask := Neighbors.mask (physicalSchedule h low r k w)
  let enter := Butterfly.selected mask ((finRotate _).symm v.1) inc
  (Neighbors.predecessor v.2 enter).map (· ∘ Fin.castAdd (memoryWidth h low w))

/-- The arithmetic window and physical predecessor agree with the abstract local clock check. -/
theorem clock_iff {h low r k w base : ℕ} (cmp : Family)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h) (fixedAt pre ticks : ℕ)
    (start : Row r k) (out inc : Bool → Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    (∀ o : Offset low, L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop →
      Clock.native cmp control alu p (predecessorTick v pre start out inc o)
        (terminalTick v out o)) ↔
    Clock.checks pre (pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false))
      (fun (_ : Fin ticks) => Clock.native cmp control alu p)
      v.2 (terminalTick v out) (edge v inc) := by
  intro L
  have window (o : Offset low) :
      (L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop) ↔
        pre ≤ (Batcher.row v.2 o).val ∧ (Batcher.row v.2 o).val < pre + ticks := by
    have h : L.origin + o.val = (Batcher.row v.2 o).val := Nat.add_comm ..
    change (pre ≤ _ ∧ _ < pre + ticks) ↔ _
    rw [h]
  constructor
  · intro h o
    dsimp only
    split
    · rename_i ho
      simpa only [predecessorTick, edge] using h o ((window o).mpr ho)
    · trivial
  · intro h o ho
    have hn := h o
    dsimp only at hn
    rw [dite_eq_left ((window o).mp ho)] at hn
    simpa only [predecessorTick, edge] using hn

/-- Execute the native chronological bucket on its physical memory, preserving all cells. -/
theorem exec_with {h low r k w base m : ℕ} (dispatch : Fetch.Backend) (cmp : Family)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h)
    (fixedAt pre ticks : ℕ) (start : Row r k) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238)
    (out inc : Bool → Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let columnCost := 110 * k + 3 * dispatch.ticks + 11 * (w + 1) + 533
    let eventCost :=
      88 * k + 3 * dispatch.ticks + 11 * (w + 1) + 16 * EventOutput.probeWidth w + 503
    Fits m (2 ^ low) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    (∀ o : Offset low, Fits m (L.origin + o.val) ∧ Fits m (L.previous o.val + (r + 2) * k) ∧
      Fits m (L.current o.val + tickWidth r k w)) →
    (∀ b i, mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (packedRow start j).toNat) →
    dispatch.Sound m p mem →
    ∃ y, ExecWithin m (codeWith dispatch.program)
        (initialWith dispatch L low r k w mem offsetScratch columnScratch eventScratch) y
        (((r + 2) * (2 ^ low * columnCost + 560) + 2) + (2 ^ low * eventCost + 2) + 1) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔
        Clock.checks pre (pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false))
          (fun (_ : Fin ticks) => Clock.native cmp control alu p)
          v.2 (terminalTick v out) (edge v inc)) := by
  intro L P columnCost eventCost hN hR hk hw hBudget hK h13 hRoom ho hi hf sound
  obtain ⟨a, ha, ham, hab, hav⟩ := AllColumns.exec_with (base := base)
    dispatch cmp control alu p v fixedAt pre ticks start mem offsetScratch columnScratch out inc
      hN hR hk hw hBudget hK h13 hRoom ho hi hf sound
  obtain ⟨b, hb, hbm, hbb, hbv⟩ := OffsetSweep.event_exec_with (base := base)
    dispatch control alu p v fixedAt pre ticks start mem eventScratch out inc
      hN hR hk hw hBudget h13 hRoom ho hi hf sound
  have leftMem :
      (AllColumns.initialWith dispatch L low r k w mem offsetScratch columnScratch).mem = mem := rfl
  have rightMem : (OffsetSweep.eventInitialWith dispatch L low r k w mem eventScratch).mem = mem :=
    EventReplay.Caller.stepInitial_mem_with dispatch L 0 r k w mem
  obtain ⟨y, hy, hmem, hbit, hval⟩ := BucketLaunch.both_exec
    AllColumns.verdict (OffsetSweep.verdict 238) (h13.of_le (by decide : 1 ≤ 13))
      ha hb (rightMem.trans leftMem.symm) (ham.trans leftMem.symm) (hbm.trans rightMem.symm)
      hab hbb
  refine ⟨y, hy, hmem.trans leftMem, hbit, hval.trans ?_⟩
  refine (and_congr hav hbv).trans (Iff.trans ?_ (clock_iff (base := base) cmp control alu p v
    fixedAt pre ticks start out inc))
  constructor
  · exact fun ⟨hd, he⟩ o ho' => ⟨hd o ho', he o ho'⟩
  · exact fun h => ⟨fun o ho' => (h o ho').1, fun o ho' => (h o ho').2⟩
/-- Execute the native chronological bucket on its physical memory, preserving all cells. -/
theorem exec {h low r k w base m : ℕ} (cmp : Family)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h)
    (fixedAt pre ticks : ℕ) (start : Row r k) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238)
    (out inc : Bool → Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let columnCost := 110 * k + 9 * p.length + 11 * (w + 1) + 545
    let eventCost := 88 * k + 9 * p.length + 11 * (w + 1) + 16 * EventOutput.probeWidth w + 515
    Fits m (2 ^ low) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    (∀ o : Offset low, Fits m (L.origin + o.val) ∧ Fits m (L.previous o.val + (r + 2) * k) ∧
      Fits m (L.current o.val + tickWidth r k w)) →
    (∀ b i, mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (packedRow start j).toNat) →
    (∀ ins ∈ p, Fetch.FitsFields m (fields (some ins))) →
    ∃ y, ExecWithin m (code p) (initial L low r k w mem offsetScratch columnScratch eventScratch) y
        (((r + 2) * (2 ^ low * columnCost + 560) + 2) + (2 ^ low * eventCost + 2) + 1) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔
        Clock.checks pre (pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false))
          (fun (_ : Fin ticks) => Clock.native cmp control alu p)
          v.2 (terminalTick v out) (edge v inc)) := by
  intro L P columnCost eventCost hN hR hk hw hBudget hK h13 hRoom ho hi hf hFits
  obtain ⟨y, hr, hm, hb, hv⟩ := exec_with (base := base) (Fetch.Backend.embedded p)
    cmp control alu p v fixedAt pre ticks start mem offsetScratch columnScratch eventScratch out inc
      hN hR hk hw hBudget hK h13 hRoom ho hi hf (Fetch.Backend.embedded_sound p mem hFits)
  rw [codeWith_embedded, initialWith_embedded] at hr
  have hColumn : 110 * k + 3 * (3 * p.length + 4) + 11 * (w + 1) + 533 = columnCost := by
    dsimp only [columnCost]
    omega
  have hEvent : 88 * k + 3 * (3 * p.length + 4) + 11 * (w + 1) +
      16 * EventOutput.probeWidth w + 503 = eventCost := by
    dsimp only [eventCost]
    omega
  simp only [Fetch.Backend.embedded, hColumn, hEvent] at hr
  exact ⟨y, hr, hm, hb, hv⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Bucket
