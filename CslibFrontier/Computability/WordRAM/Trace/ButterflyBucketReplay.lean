/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketPrefix
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalBounds
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLiterals
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalAllColumns

/-!
# Native launch, layer, and chronological replay of a cursor-zero bucket

The launch and scheduled-layer checks share the same physical four-port
packet with the complete chronological check. A single verdict records
their conjunction and the program preserves the packet for later readers.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketReplay

open Layers Probe Clock

/-- Replay with the chosen executable instruction fetch. -/
def codeWith (lookup : Code .exact 7) : Code .exact 1735 :=
  BucketLaunch.both BucketPrefix.code (Chronological.Bucket.codeWith lookup)
    BucketPrefix.verdict Chronological.Bucket.verdict

/-- The two physical verifiers use separate register banks and shared read-only memory. -/
def code {r : ℕ} (p : List (Jobs.Instruction .exact r)) : Code .exact 1735 :=
  BucketLaunch.both BucketPrefix.code (Chronological.Bucket.code p)
    BucketPrefix.verdict Chronological.Bucket.verdict

/-- The single native verdict of the composed replay. -/
abbrev verdict : Fin 1735 := Fin.natAdd 163 Chronological.Bucket.verdict

/-- Initialize both replay banks against the same read-only physical packet. -/
noncomputable def initialWith {h w : ℕ} (dispatch : Chronological.Fetch.Backend)
    (v : Position h) (low t r k base fixedAt tape : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238) : Data 1735 :=
  let pre := (Clock.literals h low t advice).length
  let width := Clock.tickWidth r k w + Clock.memoryWidth h low w
  let P := RelayScan.physical v.1 low width base
  let E := BucketEvents.physical v.1 v.2 low r k w base
  let G := BucketLiterals.Scan.physical v low r k w base pre
  let pad := 2 ^ (h + low) - (advice.length + t)
  let first := LiteralSlices.cut pad advice.length E.time
  let plen := (r + 2) * k + (w + 1)
  let L : BucketLiterals.Layout := ⟨fixedAt, plen, pad, plen + 1 + (w + 1), w, pad + first, tape⟩
  let copies := P.outBase true + SlotDirection.cells h low * width
  let last := P.outBase false + (SlotDirection.cells h low - 1) * width
  BucketLaunch.pair (BucketLaunch.pair (BucketLaunch.initial P (h * width) copies last E G L mem)
      (ComparatorLoop.initial v low r k w base mem))
    (Chronological.Bucket.initialWith dispatch
      (Chronological.physical v low r k w base fixedAt pre t)
      low r k w mem offsetScratch columnScratch eventScratch)

/-- Initialize the physical packet geometry, clipped literal accessor and chronological banks. -/
noncomputable def initial {h w : ℕ} (v : Position h) (low t r k base fixedAt tape : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238) : Data 1735 :=
  let pre := (Clock.literals h low t advice).length
  let width := Clock.tickWidth r k w + Clock.memoryWidth h low w
  let P := RelayScan.physical v.1 low width base
  let E := BucketEvents.physical v.1 v.2 low r k w base
  let G := BucketLiterals.Scan.physical v low r k w base pre
  let pad := 2 ^ (h + low) - (advice.length + t)
  let first := LiteralSlices.cut pad advice.length E.time
  let plen := (r + 2) * k + (w + 1)
  let L : BucketLiterals.Layout := ⟨fixedAt, plen, pad, plen + 1 + (w + 1), w, pad + first, tape⟩
  let copies := P.outBase true + SlotDirection.cells h low * width
  let last := P.outBase false + (SlotDirection.cells h low - 1) * width
  BucketLaunch.pair (BucketLaunch.pair (BucketLaunch.initial P (h * width) copies last E G L mem)
      (ComparatorLoop.initial v low r k w base mem))
    (Chronological.Bucket.initial (Chronological.physical v low r k w base fixedAt pre t)
      low r k w mem offsetScratch columnScratch eventScratch)

/-- Ready bucket registers leave all physical input memory in place. -/
@[simp] theorem initial_mem {h w : ℕ} (v : Position h) (low t r k base fixedAt tape : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238) :
    (initial v low t r k base fixedAt tape advice mem
      offsetScratch columnScratch eventScratch).mem = mem := by
  simp only [initial, BucketLaunch.pair, BucketLaunch.initial_mem]

/-- Embedded instruction dispatch recovers the original replay code. -/
theorem codeWith_embedded {r : ℕ} (p : List (Jobs.Instruction .exact r)) :
    codeWith (Chronological.Fetch.Backend.embedded p).program = code p := by
  simp only [codeWith, code, Chronological.Bucket.codeWith_embedded]

/-- Embedded instruction dispatch recovers the original replay template. -/
theorem initialWith_embedded {q h w : ℕ} (p : List (Jobs.Instruction .exact q))
    (v : Position h) (low t r k base fixedAt tape : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238) :
    initialWith (Chronological.Fetch.Backend.embedded p) v low t r k base fixedAt tape advice mem
        offsetScratch columnScratch eventScratch =
      initial v low t r k base fixedAt tape advice mem
        offsetScratch columnScratch eventScratch := by
  simp only [initialWith, initial, Chronological.Bucket.initialWith_embedded]

/-- The physical replay template with runtime fetch retains memory. -/
theorem initial_mem_with {h w : ℕ} (dispatch : Chronological.Fetch.Backend) (v : Position h)
    (low t r k base fixedAt tape : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238) :
    (initialWith dispatch v low t r k base fixedAt tape advice mem
      offsetScratch columnScratch eventScratch).mem = mem := by
  simp only [initialWith, BucketLaunch.pair, BucketLaunch.initial_mem]

/-- The cursor-zero native replay checks launch, scheduled updates, and the actual local clock.
Both phases run within their stated clocks and preserve all four port buffers and fixed input. -/
theorem exec_with {h low t r k w m base : ℕ} (dispatch : Chronological.Fetch.Backend)
    (v : Position h) (hv : v.1.val = 0)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r))
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cover : advice.length + t ≤ 2 ^ (h + low))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
    (start : RowAdjacency.Row r k) (fixedAt tape : ℕ) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let pre := (Clock.literals h low t advice).length
    let cap := Clock.length_literals advice cover
    let width := Clock.tickWidth r k w + Clock.memoryWidth h low w
    let P := RelayScan.physical v.1 low width base
    let E := BucketEvents.physical v.1 v.2 low r k w base
    let G := BucketLiterals.Scan.physical v low r k w base pre
    let pad := 2 ^ (h + low) - (advice.length + t)
    let first := LiteralSlices.cut pad advice.length E.time
    let plen := (r + 2) * k + (w + 1)
    let L : BucketLiterals.Layout := ⟨fixedAt, plen, pad, plen + 1 + (w + 1), w, pad + first, tape⟩
    let slice := Clock.bucketAdvice h low t advice v.2
    let issued := Clock.issuedLiteral E.time pad first slice
    let mask := Neighbors.mask (Clock.physicalSchedule h low r k w)
    let selected := Butterfly.selected mask v.1 out
    let src := FreeInput.input selected
    let prefixCost := 55 * P.slots + 11 * (h * width) + 23 * (E.rows * E.suffix) +
      31 * (G.rows * G.chron) +
      ComparatorLoop.Count h low * (14 * (w + 1 + (h + low)) + 11 * width + 126) + 16
    let columnCost := 110 * k + 3 * dispatch.ticks + 11 * (w + 1) + 533
    let eventCost :=
      88 * k + 3 * dispatch.ticks + 11 * (w + 1) + 16 * EventOutput.probeWidth w + 503
    Fits m (base + 4 * P.slots + 2 * (h + low)) →
    Fits m (2 ^ (h + low)) → BucketLiterals.Scan.Ready G L m →
    Fits m (fixedAt + plen) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Chronological.Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    dispatch.Sound m p mem →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    (∀ j : Fin plen, mem (fixedAt + j.val) = (BucketLiterals.fixedWord w start j).toNat) →
    (∀ i : Fin slice.length, ∀ j : Fin w, mem (tape + i.val * w + j.val) =
      (BitString.highBits w (slice[i]).2.val j).toNat) →
    ∃ y, ExecWithin m (codeWith dispatch.program)
        (initialWith dispatch v low t r k base fixedAt tape advice mem
          offsetScratch columnScratch eventScratch) y
        (prefixCost + (((r + 2) * (2 ^ low * columnCost + 560) + 2) +
          (2 ^ low * eventCost + 2) + 1) + 1) ∧ y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔
        (Butterfly.checks mask (fun _ _ => true) v out inc ∧
          Clock.localRows pre cap start v.2 issued (Clock.recoverTicks pre cap.le v.2 src) = src ∧
          Neighbors.checks (Clock.physicalSchedule h low r k w) (fun _ => src) v.2 selected
            (Butterfly.selected mask ((finRotate _).symm v.1) inc)) ∧
        Clock.checks pre (pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false))
          (fun (_ : Fin t) => Clock.native cmp control alu p)
          v.2 (Chronological.terminalTick v out) (Chronological.Bucket.edge v inc)) := by
  intro pre cap width P E G pad first plen L slice issued mask selected src prefixCost columnCost
    eventCost hRoom hTime hLiteral hFixed hR hk hw hBudget hK h13 sound ho hi hf hTape
  obtain ⟨a, ha, ham, hab, hav⟩ := BucketPrefix.exec v hv advice cover dense start fixedAt tape
    mem out inc hRoom hTime hLiteral ho hi hf hTape
  have hRow : ∀ j : Fin ((r + 2) * k),
      mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat := by
    intro j
    simpa only [BucketLiterals.fixedWord, Fin.append_left, Fin.val_castAdd] using
      (hf (Fin.castAdd (w + 1) j))
  have hPacket : Fits m (base + 4 * P.slots) := hRoom.of_le (Nat.le_add_right ..)
  have hFixedRow : Fits m (fixedAt + (r + 2) * k) := hFixed.of_le (by dsimp only [plen]; omega)
  obtain ⟨hOffset, hAddresses⟩ := Chronological.address_bounds (base := base)
    (low := low) (r := r) (k := k) (w := w) v fixedAt pre t hTime hPacket hFixedRow
  obtain ⟨b, hb, hbm, hbb, hbv⟩ := Chronological.Bucket.exec_with (base := base)
    dispatch cmp control alu p v fixedAt pre t start mem offsetScratch columnScratch eventScratch
      out inc hOffset hR hk hw hBudget hK h13 hAddresses ho hi hRow sound
  let copies := P.outBase true + SlotDirection.cells h low * width
  let last := P.outBase false + (SlotDirection.cells h low - 1) * width
  have hLaunch := BucketLaunch.initial_mem P (h * width) copies last E G L mem
  have hRight : (Chronological.Bucket.initialWith dispatch
      (Chronological.physical v low r k w base fixedAt pre t)
      low r k w mem offsetScratch columnScratch eventScratch).mem = mem := rfl
  obtain ⟨y, hy, hm, hbit, hval⟩ := BucketLaunch.both_exec
    BucketPrefix.verdict Chronological.Bucket.verdict (h13.of_le (by decide : 1 ≤ 13))
      ha hb (hRight.trans hLaunch.symm) (ham.trans hLaunch.symm) (hbm.trans hRight.symm)
      hab hbb
  exact ⟨y, hy, hm.trans hLaunch, hbit, hval.trans (and_congr hav hbv)⟩
/-- The cursor-zero native replay checks launch, scheduled updates, and the actual local clock.
Both phases run within their stated clocks and preserve all four port buffers and fixed input. -/
theorem exec {h low t r k w m base : ℕ} (v : Position h) (hv : v.1.val = 0)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r))
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cover : advice.length + t ≤ 2 ^ (h + low))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
    (start : RowAdjacency.Row r k) (fixedAt tape : ℕ) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let pre := (Clock.literals h low t advice).length
    let cap := Clock.length_literals advice cover
    let width := Clock.tickWidth r k w + Clock.memoryWidth h low w
    let P := RelayScan.physical v.1 low width base
    let E := BucketEvents.physical v.1 v.2 low r k w base
    let G := BucketLiterals.Scan.physical v low r k w base pre
    let pad := 2 ^ (h + low) - (advice.length + t)
    let first := LiteralSlices.cut pad advice.length E.time
    let plen := (r + 2) * k + (w + 1)
    let L : BucketLiterals.Layout := ⟨fixedAt, plen, pad, plen + 1 + (w + 1), w, pad + first, tape⟩
    let slice := Clock.bucketAdvice h low t advice v.2
    let issued := Clock.issuedLiteral E.time pad first slice
    let mask := Neighbors.mask (Clock.physicalSchedule h low r k w)
    let selected := Butterfly.selected mask v.1 out
    let src := FreeInput.input selected
    let prefixCost := 55 * P.slots + 11 * (h * width) + 23 * (E.rows * E.suffix) +
      31 * (G.rows * G.chron) +
      ComparatorLoop.Count h low * (14 * (w + 1 + (h + low)) + 11 * width + 126) + 16
    let columnCost := 110 * k + 9 * p.length + 11 * (w + 1) + 545
    let eventCost := 88 * k + 9 * p.length + 11 * (w + 1) + 16 * EventOutput.probeWidth w + 515
    Fits m (base + 4 * P.slots + 2 * (h + low)) →
    Fits m (2 ^ (h + low)) → BucketLiterals.Scan.Ready G L m →
    Fits m (fixedAt + plen) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Chronological.Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    (∀ ins ∈ p, Chronological.Fetch.FitsFields m (fields (some ins))) →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    (∀ j : Fin plen, mem (fixedAt + j.val) = (BucketLiterals.fixedWord w start j).toNat) →
    (∀ i : Fin slice.length, ∀ j : Fin w, mem (tape + i.val * w + j.val) =
      (BitString.highBits w (slice[i]).2.val j).toNat) →
    ∃ y, ExecWithin m (code p)
        (initial v low t r k base fixedAt tape advice mem
          offsetScratch columnScratch eventScratch) y
        (prefixCost + (((r + 2) * (2 ^ low * columnCost + 560) + 2) +
          (2 ^ low * eventCost + 2) + 1) + 1) ∧ y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔
        (Butterfly.checks mask (fun _ _ => true) v out inc ∧
          Clock.localRows pre cap start v.2 issued (Clock.recoverTicks pre cap.le v.2 src) = src ∧
          Neighbors.checks (Clock.physicalSchedule h low r k w) (fun _ => src) v.2 selected
            (Butterfly.selected mask ((finRotate _).symm v.1) inc)) ∧
        Clock.checks pre (pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false))
          (fun (_ : Fin t) => Clock.native cmp control alu p)
          v.2 (Chronological.terminalTick v out) (Chronological.Bucket.edge v inc)) := by
  intro pre cap width P E G pad first plen L slice issued mask selected src prefixCost columnCost
    eventCost hRoom hTime hLiteral hFixed hR hk hw hBudget hK h13 hFits ho hi hf hTape
  obtain ⟨y, hr, hm, hb, hv⟩ := exec_with (base := base) (Chronological.Fetch.Backend.embedded p)
    v hv cmp control alu p advice cover dense start fixedAt tape mem offsetScratch columnScratch
      eventScratch out inc hRoom hTime hLiteral hFixed hR hk hw hBudget hK h13
        (Chronological.Fetch.Backend.embedded_sound p mem hFits) ho hi hf hTape
  rw [codeWith_embedded, initialWith_embedded] at hr
  have hColumn : 110 * k + 3 * (3 * p.length + 4) + 11 * (w + 1) + 533 = columnCost := by
    dsimp only [columnCost]
    omega
  have hEvent : 88 * k + 3 * (3 * p.length + 4) + 11 * (w + 1) +
      16 * EventOutput.probeWidth w + 503 = eventCost := by
    dsimp only [eventCost]
    omega
  simp only [Chronological.Fetch.Backend.embedded, hColumn, hEvent] at hr
  exact ⟨y, hr, hm, hb, hv⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketReplay
