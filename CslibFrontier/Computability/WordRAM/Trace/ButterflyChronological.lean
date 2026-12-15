/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorArguments
public import CslibFrontier.Computability.WordRAM.PackedFieldScan
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Physical addresses for chronological replay

At cursor zero, each active chronological test reads the terminal outgoing row
and its predecessor. The predecessor can come from the previous offset, an occupied
incoming carry slot, or the fixed starting row. The native selector computes the
two addresses directly from the current offset and tests the active clock window.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological

open Layers Probe Clock

/-- Geometry for accessing chronological tests in the terminal layer. -/
structure Layout where
  /-- First absolute row of this bucket. -/
  origin : ℕ
  /-- Width of one complete physical row. -/
  stride : ℕ
  /-- First terminal outgoing row. -/
  terminal : ℕ
  /-- Incoming copy of the preceding bucket's terminal row. -/
  edge : ℕ
  /-- Public fixed initial row. -/
  start : ℕ
  /-- First active row of the clock. -/
  first : ℕ
  /-- Exclusive end of the active clock. -/
  stop : ℕ

/-- Address of the current terminal word. -/
def Layout.current (L : Layout) (o : ℕ) : ℕ := L.terminal + o * L.stride

/-- Address of the predecessor used by the chronological transition. -/
def Layout.previous (L : Layout) (o : ℕ) : ℕ :=
  if L.origin + o = L.first then L.start
  else if o = 0 then L.edge
  else L.current o - L.stride

/-- The terminal word is stationary on the outgoing stay buffer. Carry slots on
the incoming buffers are selected at the cyclic predecessor of the current cursor. -/
@[expose] noncomputable def physical {h : ℕ} (v : Position h)
    (low r k w base fixedAt pre ticks : ℕ) : Layout :=
  let width := tickWidth r k w + memoryWidth h low w
  let P := RelayScan.physical v.1 low width base
  let edge := if hl : 0 < v.2.val then
    let j := Neighbors.carry v.2 hl
    P.incBase (decide (((finRotate _).symm v.1).val ≤ j.val)) +
      (SlotDirection.cells h low + j.val) * width
    else fixedAt
  ⟨2 ^ low * v.2.val, width, P.outBase false + ((h + low) * (h + low) * 2 ^ low) * width,
    edge, fixedAt, pre, pre + ticks⟩

/-- The actual terminal outgoing bit is at the current row address. -/
theorem current_read {h low r k w base : ℕ} (v : Position h)
    (fixedAt pre ticks : ℕ) (mem : ℕ → ℕ) (out : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let mask := Neighbors.mask (physicalSchedule h low r k w)
    let exit := Butterfly.selected mask v.1 out
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      ∀ (o : Offset low) (b : Fin L.stride),
        mem (L.current o.val + b.val) =
          (exit (.inl (Fin.last ((h + low) * (h + low)), o, b))).toNat := by
  intro L P mask exit image o b
  let key := Memory.sortKey (h + low) (w + 1) w
  have side : (mask (.inl (Fin.last ((h + low) * (h + low)), o, b))).val.testBit v.1.val =
      false := BucketCopies.terminal_side (low := low) (side := tickWidth r k w) key v.1 b
  change mem (L.current o.val + b.val) = (out _ _).toNat
  rw [side, ← image false]
  simp only [L, Layout.current, physical, P, SlotDirection.ordinal, Fin.val_last, Nat.add_mul,
    Nat.add_assoc]

/-- The selected incoming carry word is exactly the predecessor supplied by the
occupied incoming ports at a nonzero lane. -/
theorem edge_read {h low r k w base : ℕ} (v : Position h) (hl : 0 < v.2.val)
    (fixedAt pre ticks : ℕ) (mem : ℕ → ℕ) (inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let mask := Neighbors.mask (physicalSchedule h low r k w)
    let enter := Butterfly.selected mask ((finRotate _).symm v.1) inc
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
      ∀ b : Fin L.stride,
        mem (L.edge + b.val) = (enter (.inr (Neighbors.carry v.2 hl, b))).toNat := by
  intro L P mask enter image b
  let j := Neighbors.carry v.2 hl
  have side : (mask (.inr (j, b))).val.testBit ((finRotate _).symm v.1).val =
      decide (((finRotate _).symm v.1).val ≤ j.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [mask, Neighbors.mask, rowMask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  change mem (L.edge + b.val) = (inc _ _).toNat
  rw [side]
  have he := image (decide (((finRotate _).symm v.1).val ≤ j.val)) (.inr (j, b))
  rw [← he]
  simp only [L, P, physical, hl, ↓reduceDIte, SlotDirection.ordinal, j, Nat.add_assoc]

/-- Chronological word in the occupied terminal row. -/
@[expose] noncomputable def terminalTick {h low r k w : ℕ} (v : Position h)
    (out : Bool → Clock.Port h low r k w → Bool) (o : Offset low) : BitString (tickWidth r k w) :=
  let mask := Neighbors.mask (physicalSchedule h low r k w)
  let exit := Butterfly.selected mask v.1 out
  fun b => exit (.inl (Fin.last ((h + low) * (h + low)), o, Fin.castAdd (memoryWidth h low w) b))

/-- Chronological predecessor supplied by the fixed start or the occupied ports. -/
@[expose] noncomputable def predecessorTick {h low r k w : ℕ} (v : Position h) (pre : ℕ)
    (start : RowAdjacency.Row r k) (out inc : Bool → Clock.Port h low r k w → Bool)
    (o : Offset low) : BitString (tickWidth r k w) :=
  let mask := Neighbors.mask (physicalSchedule h low r k w)
  let enter := Butterfly.selected mask ((finRotate _).symm v.1) inc
  let edge := (Neighbors.predecessor v.2 enter).map (· ∘ Fin.castAdd (memoryWidth h low w))
  let seed := pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false)
  if (Batcher.row v.2 o).val = pre then seed
  else (Memory.nearby (terminalTick v out) edge o).getD seed

/-- Reading the selected physical addresses recovers exactly the register bits and
current tick used by the local chronological predicate. The fixed source only
needs the register prefix, because the predecessor's choice and event are unread. -/
theorem fields_read {h low r k w base : ℕ} (v : Position h) (fixedAt pre ticks : ℕ)
    (start : RowAdjacency.Row r k) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let C := tickWidth r k w
    let D := (r + 2) * k
    let P := RelayScan.physical v.1 low L.stride base
    let mask := Neighbors.mask (physicalSchedule h low r k w)
    let exit := Butterfly.selected mask v.1 out
    let enter := Butterfly.selected mask ((finRotate _).symm v.1) inc
    let word : Offset low → BitString C := fun o b =>
      exit (.inl (Fin.last ((h + low) * (h + low)), o, Fin.castAdd (memoryWidth h low w) b))
    let carried := (Neighbors.predecessor v.2 enter).map (· ∘ Fin.castAdd (memoryWidth h low w))
    let initialWord := pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false)
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    (∀ j : Fin D, mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    ∀ o : Offset low,
      let before := if (Batcher.row v.2 o).val = pre then initialWord
        else (Memory.nearby word carried o).getD initialWord
      PackedFieldScan.bits mem (L.current o.val) C = word o ∧
      PackedFieldScan.bits mem (L.previous o.val) D =
        before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1) := by
  intro L C D P mask exit enter word carried initialWord ho hi hfixed o before
  have hcurrent (o : Offset low) : PackedFieldScan.bits mem (L.current o.val) C = word o := by
    funext b
    have hbit := current_read (base := base) v fixedAt pre ticks mem out ho o
      (Fin.castAdd (memoryWidth h low w) b)
    change decide (mem (L.current o.val + b.val) = 1) = word o b
    rw [show mem (L.current o.val + b.val) = (word o b).toNat from hbit]
    cases word o b <;> rfl
  refine ⟨hcurrent o, ?_⟩
  have hrow : (Batcher.row v.2 o).val = L.origin + o.val := Nat.add_comm ..
  have hf : PackedFieldScan.bits mem fixedAt D = RowAdjacency.packedRow start := by
    funext b
    change decide (mem (fixedAt + b.val) = 1) = _
    rw [hfixed b]
    cases RowAdjacency.packedRow start b <;> rfl
  have hinit : initialWord ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1) =
      RowAdjacency.packedRow start := by
    funext b
    change pack start _ _ (Fin.castAdd _ (Fin.castAdd _ b)) = _
    simp only [pack, Fin.append_left]
  by_cases he : L.origin + o.val = pre
  · have hPrev : L.previous o.val = fixedAt := by
      unfold Layout.previous
      exact ite_eq_left (show L.origin + o.val = L.first from he)
    simpa only [before, hrow, he, ↓reduceIte, hPrev, hinit] using hf
  · by_cases hn : 0 < o.val
    · let p : Offset low := ⟨o.val - 1, by have := o.isLt; omega⟩
      have ha : L.current o.val - L.stride = L.current p.val := by
        have hs : o.val - 1 + 1 = o.val := by omega
        have hsplit : o.val * L.stride = (o.val - 1) * L.stride + L.stride := by
          conv_lhs => rw [← hs]
          rw [Nat.add_mul, Nat.one_mul]
        simp only [Layout.current, p]
        rw [hsplit, ← Nat.add_assoc, Nat.add_sub_cancel]
      have htake : PackedFieldScan.bits mem (L.current p.val) D =
          word p ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1) := by
        funext b
        exact congrFun (hcurrent p) (Fin.castAdd _ (Fin.castAdd _ b))
      have eoff : o.val ≠ 0 := Nat.ne_of_gt hn
      have hPrev : L.previous o.val = L.current p.val := by
        unfold Layout.previous
        rw [ite_eq_right (show L.origin + o.val ≠ L.first from he), ite_eq_right eoff, ha]
      rw [hPrev]
      simpa only [before, hrow, he, Memory.nearby, hn, ↓reduceIte, ↓reduceDIte, Option.getD_some,
        p] using htake
    · have hz : o.val = 0 := by omega
      have hPrev : L.previous o.val = L.edge := by
        unfold Layout.previous
        rw [ite_eq_right (show L.origin + o.val ≠ L.first from he), ite_eq_left hz]
      rw [hPrev]
      by_cases hl : 0 < v.2.val
      · funext b
        let i : Fin L.stride := Fin.castAdd (memoryWidth h low w)
          (Fin.castAdd (EventOutput.outputWidth w) (Fin.castAdd (w + 1) b))
        have hb := edge_read (base := base) v hl fixedAt pre ticks mem inc hi i
        have hx : decide (mem (L.edge + i.val) = 1) =
            enter (.inr (Neighbors.carry v.2 hl, i)) := by
          rw [show mem (L.edge + i.val) =
            (enter (.inr (Neighbors.carry v.2 hl, i))).toNat from hb]
          cases enter (.inr (Neighbors.carry v.2 hl, i)) <;> rfl
        simpa only [before, hrow, he, Memory.nearby, hn, Neighbors.predecessor, carried, hl,
          ↓reduceDIte, ↓reduceIte, Option.map_some, Option.getD_some, PackedFieldScan.bits,
          Function.comp_def, i, Fin.val_castAdd] using hx
      · have hs : L.edge = fixedAt := by simp only [L, physical, hl, ↓reduceDIte]
        simpa only [before, hrow, he, Memory.nearby, hn, Neighbors.predecessor, carried, hl,
          ↓reduceDIte, ↓reduceIte, Option.map_none, Option.getD_none, hinit, hs] using hf

private abbrev off : Fin 13 := 0
private abbrev origin : Fin 13 := 1
private abbrev stride : Fin 13 := 2
private abbrev terminal : Fin 13 := 3
private abbrev edge : Fin 13 := 4
private abbrev start : Fin 13 := 5
private abbrev first : Fin 13 := 6
private abbrev stop : Fin 13 := 7
private abbrev zero : Fin 13 := 8
private abbrev absolute : Fin 13 := 9

/-- Bit indicating a row in the active clock window. -/
abbrev active : Fin 13 := 10

/-- The selected current word address. -/
abbrev current : Fin 13 := 11

/-- The selected predecessor word address. -/
abbrev previous : Fin 13 := 12

private def addresses : Code .exact 13 :=
  .seq (ram_exact[current ← off * stride; current ← terminal + current]) <|
    .branch (.eq absolute first) (.op (.copy previous start)) <|
      .branch (.eq off zero) (.op (.copy previous edge))
        (.op (.exactBin .sub previous current stride))

private def idle : Code .exact 13 := ram_exact[active ← #0; current ← #0; previous ← #0]

/-- A fixed read-only selector for one chronological test. Inactive rows return no addresses. -/
def code : Code .exact 13 :=
  .seq (.op (.exactBin .add absolute origin off)) <|
    .branch (.lt absolute first) idle <|
      .branch (.lt absolute stop) (.seq (.op (.const active 1)) addresses) idle

/-- Immutable geometry, the current offset, and an arbitrary common memory. -/
@[expose] def initial (L : Layout) (o : ℕ) (mem : ℕ → ℕ) : Data 13 :=
  ⟨![o, L.origin, L.stride, L.terminal, L.edge, L.start, L.first, L.stop,
    0, 0, 0, 0, 0], mem⟩

/-- The live input registers of the selector. Scratch registers may be dirty. -/
@[expose] def Ready (L : Layout) (o : ℕ) (x : Data 13) : Prop :=
  ∀ j : Fin 13, j.val ≤ 8 → x.regs j = (initial L o x.mem).regs j

private theorem addresses_exec {m o : ℕ} {L : Layout} (x : Data 13) (H : Ready L o x)
    (hAbs : x.regs absolute = L.origin + o) (hCurrent : Fits m (L.current o)) :
    ∃ y, ExecWithin m addresses x y 8 ∧ y.mem = x.mem ∧
      y.regs current = L.current o ∧ y.regs previous = L.previous o := by
  unfold Ready at H
  have hProd := hCurrent.of_le (Nat.le_add_left (o * L.stride) L.terminal)
  have hPrev := hCurrent.of_le (Nat.sub_le (L.current o) L.stride)
  unfold Layout.current at hCurrent hPrev
  have hSub (ho : o ≠ 0) : L.stride ≤ L.terminal + o * L.stride :=
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ho)).trans (Nat.le_add_left ..)
  wram_exec [addresses, H, initial, Matrix.cons_val, off, stride, terminal, edge, start, first,
    zero, hProd, hCurrent, hPrev, hAbs, hSub, Layout.current]
  all_goals
    wram_simp
    clear H
    simp_all [Layout.current, Layout.previous]

/-- Select the chronological addresses within fourteen native ticks, without writing memory. -/
theorem exec_from {m o : ℕ} {L : Layout} (x : Data 13) (H : Ready L o x)
    (hAbs : Fits m (L.origin + o)) (hCurrent : Fits m (L.current o)) (hOne : Fits m 1) :
    ∃ y, ExecWithin m code x y 14 ∧ y.mem = x.mem ∧ y.regs active ≤ 1 ∧
      (y.regs active = 1 ↔ L.first ≤ L.origin + o ∧ L.origin + o < L.stop) ∧
      (y.regs active = 1 → y.regs current = L.current o ∧ y.regs previous = L.previous o) := by
  have input (j : Fin 13) (h : j.val ≤ 8 := by decide) :
      x.regs j = (initial L o x.mem).regs j := H j h
  have r0 : x.regs off = o := input off
  have r1 : x.regs origin = L.origin := input origin
  have r2 : x.regs first = L.first := input first
  have r3 : x.regs stop = L.stop := input stop
  let a := x.set absolute (L.origin + o)
  have runA : ExecWithin m (.op (.exactBin .add absolute origin off)) x a 1 := by
    apply WP.execWithin
    wram_exec [a, r0, r1, hAbs]
    rfl
  let b := a.set active 1
  have runB : ExecWithin m (.op (B := .exact) (.const active 1)) a b 1 :=
    ExecWithin.const hOne
  have hAbsA : a.regs absolute = L.origin + o := by wram_simp [a]
  have hFirst : a.regs first = L.first := by wram_simp [a, r2]
  have hStop : a.regs stop = L.stop := by wram_simp [a, r3]
  obtain ⟨z, runZ, hz, hzv⟩ : ∃ z, ExecWithin m idle a z 3 ∧ z.mem = x.mem ∧
      z.regs active = 0 := by
    wram_exec [idle, fits_zero m]
    wram_simp [a]
  by_cases h : L.origin + o < L.first
  · have hc : (Cond.lt absolute first).Holds a := by
      simpa only [Cond.Holds, hAbsA, hFirst] using h
    have run : ExecWithin m code x z 5 := runA.seq (ExecWithin.branch_pos hc runZ)
    refine ⟨z, run.mono (by decide), hz, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
  · have hc : ¬ (Cond.lt absolute first).Holds a := by
      simpa only [Cond.Holds, hAbsA, hFirst] using h
    by_cases he : L.origin + o < L.stop
    · have hp : (Cond.lt absolute stop).Holds a := by
        simpa only [Cond.Holds, hAbsA, hStop] using he
      have bh : Ready L o b := by
        intro j hj
        have hja : j ≠ absolute := by intro q; subst j; contradiction
        have hjb : j ≠ active := by intro q; subst j; contradiction
        simpa only [b, a, Data.set_regs, Data.set_mem, Function.update_of_ne hja,
          Function.update_of_ne hjb] using H j hj
      obtain ⟨y, runY, hm, hyc, hyp⟩ := addresses_exec b bh
        (by wram_simp [b, hAbsA]) hCurrent
      have hAct : y.regs active = 1 :=
        (runY.regs_eq (by decide)).trans (by wram_simp [b])
      have run : ExecWithin m code x y 13 :=
        runA.seq (ExecWithin.branch_neg hc (ExecWithin.branch_pos hp (runB.seq runY)))
      refine ⟨y, run.mono (by decide), hm, ?_, ?_, ?_⟩
      · omega
      · omega
      · exact fun _ => ⟨hyc, hyp⟩
    · have hp : ¬ (Cond.lt absolute stop).Holds a := by
        simpa only [Cond.Holds, hAbsA, hStop] using he
      have run : ExecWithin m code x z 8 :=
        runA.seq (ExecWithin.branch_neg hc (ExecWithin.branch_neg hp runZ))
      refine ⟨z, run.mono (by decide), hz, ?_, ?_, ?_⟩
      · omega
      · omega
      · omega

/-- At a physical bucket, the packet bound and the clock capacity supply every
arithmetic bound for selecting a chronological transition. -/
theorem physical_exec {h low r k w base m : ℕ} (v : Position h) (o : Offset low)
    (fixedAt pre ticks : ℕ) (mem : ℕ → ℕ) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    Fits m (2 ^ (h + low)) → Fits m (base + 4 * P.slots) →
      ∃ y, ExecWithin m code (initial L o.val mem) y 14 ∧
        y.mem = mem ∧ y.regs active ≤ 1 ∧
        (y.regs active = 1 ↔ pre ≤ (Batcher.row v.2 o).val ∧
          (Batcher.row v.2 o).val < pre + ticks) ∧
        (y.regs active = 1 → y.regs current = L.current o.val ∧
          y.regs previous = L.previous o.val) := by
  intro L P time room
  have hEq : L.origin + o.val = (Batcher.row v.2 o).val := Nat.add_comm ..
  have hAbs : Fits m (L.origin + o.val) := hEq ▸ time.of_le (Batcher.row v.2 o).isLt.le
  have hCells : (h + low) * (h + low) * 2 ^ low + o.val < SlotDirection.cells h low := by
    simp only [SlotDirection.cells, Nat.add_mul, Nat.one_mul]
    have := o.isLt
    omega
  have hCurrent : Fits m (L.current o.val) := room.of_le (by
    have hWord := Nat.mul_le_mul_right L.stride hCells.le
    change base + 0 * P.slots + ((h + low) * (h + low) * 2 ^ low) * L.stride +
      o.val * L.stride ≤ base + 4 * P.slots
    simp only [Nat.zero_mul, Nat.add_zero, Nat.add_assoc, ← Nat.add_mul]
    refine Nat.add_le_add_left (hWord.trans ?_) _
    have hOrd : SlotDirection.cells h low * L.stride ≤ P.slots := by
      change _ ≤ (SlotDirection.cells h low + h) * L.stride
      exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
    omega)
  obtain ⟨y, hy, hm, hbit, hv, ha⟩ :=
    exec_from (initial L o.val mem) (fun _ _ => rfl) hAbs hCurrent
      (time.of_le (Nat.two_pow_pos _))
  refine ⟨y, hy, hm, hbit, hv.trans ?_, ha⟩
  change (pre ≤ _ ∧ _ < pre + ticks) ↔ _
  rw [hEq]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological
