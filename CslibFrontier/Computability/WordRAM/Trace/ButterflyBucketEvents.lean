/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketCopies
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyWeightedBucket
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native layer-zero event verification

Each source row carries the chronological probe and a second copy prepared
for sorting. One read-only loop tests the tied address, chronological key,
write tag and observed value, and the initially blank memory word.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketEvents

open Layers SlotDirection Probe

/-- Fixed dimensions and row bases for a cursor-zero event scan. -/
structure Layout where
  /-- Number of local rows. -/
  rows : ℕ
  /-- Base bit address of the occupied source port. -/
  source : ℕ
  /-- Absolute chronological row of the first local row. -/
  time : ℕ
  /-- Width of the chronological field. -/
  chron : ℕ
  /-- Offset of the chronological event within this field. -/
  raw : ℕ
  /-- Bit width of the memory address. -/
  address : ℕ
  /-- Bit width of the chronological index. -/
  depth : ℕ
  /-- Bit width of the observed word. -/
  word : ℕ

/-- The key consists of the address and timestamp, in that order. -/
@[expose] def Layout.key (L : Layout) : ℕ := L.address + L.depth
/-- The initial memory word starts after the raw probe. -/
@[expose] def Layout.blank (L : Layout) : ℕ := L.key + (L.address + L.word + 1)
/-- The width of the sorter suffix. -/
@[expose] def Layout.suffix (L : Layout) : ℕ := L.key + ((L.address + (L.word + L.word)) + 1)
/-- The complete source row includes its unchanged chronological field. -/
@[expose] def Layout.width (L : Layout) : ℕ := L.chron + L.suffix
/-- Address of a source row within the occupied physical port. -/
@[expose] def Layout.row (L : Layout) (i : ℕ) : ℕ := L.source + i * L.width

/-- The bit observation on the chronological word and physical row index that
must match the named bit of the routed suffix. -/
@[expose] def expected (L : Layout) (mem : ℕ → ℕ) (i b : ℕ) : ℕ :=
  if b < L.address then mem (L.row i + L.raw + (b + 1))
  else if b < L.key then ((L.time + i).testBit (L.key - (b + 1))).toNat
  else if b < L.blank then mem (L.row i + L.raw + (b - L.key))
  else 0

private abbrev index : Fin 22 := 0
private abbrev limit : Fin 22 := 1
private abbrev suffix : Fin 22 := 2
private abbrev width : Fin 22 := 3
private abbrev source : Fin 22 := 4
private abbrev time : Fin 22 := 5
private abbrev chron : Fin 22 := 6
private abbrev raw : Fin 22 := 7
private abbrev address : Fin 22 := 8
private abbrev key : Fin 22 := 9
private abbrev blank : Fin 22 := 10
private abbrev one : Fin 22 := 11
/-- Running one-bit verdict. -/
abbrev verdict : Fin 22 := 12
private abbrev row : Fin 22 := 13
private abbrev bit : Fin 22 := 14
private abbrev start : Fin 22 := 15
private abbrev actual : Fin 22 := 16
private abbrev reference : Fin 22 := 17
private abbrev tmp : Fin 22 := 18

private def readCode : Code .exact 22 :=
  ram_exact[reference ← start + raw; reference ← reference + tmp; reference ← *reference]

private def sourceBit : Code .exact 22 :=
  .branch (.lt bit address)
    (.seq (.op (.exactBin .add tmp bit one)) readCode) <|
  .branch (.lt bit key)
    (.seq (.op (.exactBin .sub tmp key one)) <|
     .seq (.op (.exactBin .sub tmp tmp bit)) <|
     .seq (.op (.exactBin .add reference time row)) <|
     .seq (.op (.exactBin .shiftRight reference reference tmp))
       (.op (.exactBin .and reference reference one))) <|
  .branch (.lt bit blank)
    (.seq (.op (.exactBin .sub tmp bit key)) readCode)
    (.op (.const reference 0))

private def loadCode : Code .exact 22 :=
  ram_exact[row ← index / suffix; bit ← index % suffix; start ← row * width;
    start ← source + start; actual ← start + chron; actual ← actual + bit;
    actual ← *actual]

private def body : Code .exact 22 :=
  .seq loadCode (.seq sourceBit <|
    .seq (.branch (.eq actual reference) (.op (.copy verdict verdict)) (.op (.const verdict 0)))
      (.op (.exactBin .add index index one)))

/-- A fixed native scan of every tied bit in the source rectangle. -/
def code : Code .exact 22 := .loop (.lt index limit) body

/-- The scan starts with the geometry and an accepting empty prefix. -/
@[expose] def initial (L : Layout) (mem : ℕ → ℕ) : Data 22 :=
  ⟨![0, L.rows * L.suffix, L.suffix, L.width, L.source, L.time, L.chron, L.raw, L.address,
    L.key, L.blank, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

/-- The scan reads only addressable bits of the source port and uses in-word times. -/
structure Ready (L : Layout) (w : ℕ) : Prop where
  /-- The chronological probe fits entirely within its source field. -/
  rawSpan : L.raw + (L.address + L.word + 1) ≤ L.chron
  /-- All source rows fit in the physical memory image. -/
  sourceEnd : Fits w (L.source + L.rows * L.width)
  /-- The absolute row indices fit in a word. -/
  timeEnd : Fits w (L.time + L.rows)
  /-- The declared row width fits even for an empty bucket. -/
  wordWidth : Fits w L.width

private def Fixed (L : Layout) (x : Data 22) : Prop :=
  ∀ j : Fin 22, 1 ≤ j.val → j.val ≤ 11 → x.regs j = (initial L x.mem).regs j

private theorem fixed_reg {L : Layout} {x : Data 22} (h : Fixed L x) (j : Fin 22)
    (hlo : 1 ≤ j.val := by decide) (hhi : j.val ≤ 11 := by decide) :
    x.regs j = (initial L x.mem).regs j := h j hlo hhi

private theorem fixed_frame : ∀ j : Fin 22, 1 ≤ j.val → j.val ≤ 11 → body.Preserves j :=
  by decide

/-- Exact arithmetic bounds for one scalar iteration of the native scan. -/
private theorem step {L : Layout} {w : ℕ} (ready : Ready L w) (x : Data 22) (hx : Fixed L x)
    (hi : x.regs index < L.rows * L.suffix) :
    let i := x.regs index / L.suffix
    let b := x.regs index % L.suffix
    ∃ y, ExecWithin w body x y 21 ∧ y.mem = x.mem ∧ y.regs index = x.regs index + 1 ∧
      y.regs verdict =
        if x.mem (L.row i + L.chron + b) = expected L x.mem i b then x.regs verdict else 0 := by
  intro i b
  have hpos : 0 < L.suffix := by unfold Layout.suffix; omega
  have hil := (Nat.div_lt_iff_lt_mul hpos).mpr hi
  have hbl := Nat.mod_lt (x.regs index) hpos
  have hWidth : L.suffix ≤ L.width := Nat.le_add_left ..
  have hLimit := ready.sourceEnd.of_le
    ((Nat.mul_le_mul_left L.rows hWidth).trans (Nat.le_add_left ..))
  have hStep := hLimit.of_le hi
  have hFitsRow : Fits w i := hLimit.of_le
    (by exact (Nat.div_le_self _ _).trans hi.le)
  have hFitsBit := ready.wordWidth.of_le (hbl.le.trans hWidth)
  have hNext : (i + 1) * L.width ≤ L.rows * L.width := Nat.mul_le_mul_right _ hil
  have hEnd : L.row i + L.width ≤ L.source + L.rows * L.width := by
    rw [Layout.row, Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left hNext _
  have fitsAddr (j : ℕ) (hj : j ≤ L.width) : Fits w (L.row i + j) :=
    ready.sourceEnd.of_le ((Nat.add_le_add_left hj _).trans hEnd)
  have hStride := ready.sourceEnd.of_le ((Nat.mul_le_mul_right L.width hil.le).trans
    (Nat.le_add_left ..))
  have hStart := fitsAddr 0 (Nat.zero_le _)
  rw [Nat.add_zero] at hStart
  have hChron := fitsAddr L.chron (Nat.le_add_right ..)
  have hDst : Fits w (L.row i + L.chron + b) := by
    rw [Nat.add_assoc]
    exact fitsAddr _ (Nat.add_le_add_left hbl.le _)
  have hRaw := fitsAddr L.raw (by have := ready.rawSpan; unfold Layout.width; omega)
  have hOne := ready.wordWidth.of_le (hpos.trans_le hWidth : 1 ≤ L.width)
  unfold Fixed at hx
  simp only [Layout.row, i, b] at hStart hChron hDst hRaw
  apply WP.exists_execWithin
  unfold body
  wram_exec [loadCode, hx, initial, Matrix.cons_val, suffix, width, source, time, chron, raw,
    address, key, blank, one, hpos, hFitsRow, hFitsBit, hStride, hStart, hChron, hDst, i, b]
  -- The four branches classify a key address, timestamp, probe body, or blank cell.
  by_cases ha : b < L.address
  · have ht := ready.wordWidth.of_le (by unfold Layout.width Layout.suffix Layout.key; omega :
      b + 1 ≤ L.width)
    have fs : Fits w (L.source + i * L.width + L.raw + (b + 1)) := by
      rw [Nat.add_assoc]
      exact fitsAddr _ (by have := ready.rawSpan; unfold Layout.width; omega)
    wram_exec [sourceBit, readCode, hx, initial, Matrix.cons_val, address, one, raw, ha, ht, fs,
      hRaw, hStep, fits_zero w, i, b] <;>
      wram_simp [expected, ha, hc, i, b, Layout.row]
  · by_cases hk : b < L.key
    · have ht := ready.timeEnd.of_le (Nat.add_le_add_left hil.le _)
      have hb := ready.wordWidth.of_le
        (by unfold Layout.width Layout.suffix; omega : L.key ≤ L.width)
      have ht1 := hb.of_le (Nat.sub_le _ 1)
      have ht2 := ht1.of_le (Nat.sub_le _ b)
      have hshift := ht.of_le (Nat.shiftRight_le (L.time + i) (L.key - 1 - b))
      have eqBit : ((L.time + i) >>> (L.key - 1 - b)) &&& 1 =
          ((L.time + i).testBit (L.key - (b + 1))).toNat := by
        rw [show L.key - 1 - b = L.key - (b + 1) by omega, Nat.and_one_is_mod,
          Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
      have hfBit : Fits w (((L.time + i) >>> (L.key - 1 - b)) &&& 1) :=
        eqBit ▸ hOne.of_le (Bool.toNat_le _)
      wram_exec [sourceBit, hx, initial, Matrix.cons_val, address, key, time, one, ha, hk,
        ht, ht1, ht2, hshift, hfBit, hStep, fits_zero w, i, b] <;>
        wram_simp [expected, ha, hk, hc, ← eqBit, i, b, Layout.row]
    · by_cases hp : b < L.blank
      · have ft := hFitsBit.of_le (Nat.sub_le b L.key)
        have hkle : L.key ≤ b := Nat.le_of_not_gt hk
        have hProbe : b - L.key ≤ L.address + L.word + 1 := by unfold Layout.blank at hp; omega
        have fs : Fits w (L.source + i * L.width + L.raw + (b - L.key)) := by
          rw [Nat.add_assoc]
          exact fitsAddr _ ((Nat.add_le_add_left hProbe _).trans
            (ready.rawSpan.trans (Nat.le_add_right ..)))
        wram_exec [sourceBit, readCode, hx, initial, Matrix.cons_val, address, key, blank, raw,
          one, ha, hk, hp, hkle, ft, fs, hRaw, hStep, fits_zero w, i, b] <;>
          wram_simp [expected, ha, hk, hp, hc, i, b, Layout.row]
      · wram_exec [sourceBit, hx, initial, Matrix.cons_val, address, key, blank, one,
          ha, hk, hp, hStep, fits_zero w, i, b] <;>
          wram_simp [expected, ha, hk, hp, hc, i, b, Layout.row]

/-- Scan a rectangle in row order. Each read-only step either retains the verdict or
clears it on a failed test. This also handles an empty rectangle. -/
theorem scan_exec {r w rows width ticks : ℕ} {index limit verdict : Fin r}
    {body : Code .exact r} (fixed : Data r → Prop)
    (test : (ℕ → ℕ) → ℕ → ℕ → Prop) [∀ m i b, Decidable (test m i b)]
    (x : Data r) (init : fixed x) (start : x.regs index = 0) (accept : x.regs verdict = 1)
    (size : ∀ s, fixed s → s.regs limit = rows * width)
    (keep : ∀ {s t}, fixed s → ExecWithin w body s t ticks → fixed t)
    (advance : ∀ s, fixed s → s.regs index < rows * width →
      ∃ t, ExecWithin w body s t ticks ∧ t.mem = s.mem ∧ t.regs index = s.regs index + 1 ∧
        t.regs verdict = if test s.mem (s.regs index / width) (s.regs index % width)
          then s.regs verdict else 0) :
    ∃ y, ExecWithin w (.loop (.lt index limit) body) x y ((ticks + 2) * (rows * width) + 2) ∧
      y.mem = x.mem ∧ y.regs verdict ≤ 1 ∧
        (y.regs verdict = 1 ↔ ∀ i < rows, ∀ b < width, test x.mem i b) := by
  obtain ⟨y, run, hm, hb, hv⟩ := BucketCopies.check_all
    (body := body) (count := rows * width) fixed
    (fun m i => test m (i / width) (i % width)) x init start accept size keep advance
  refine ⟨y, run, hm, hb, hv.trans ⟨fun all i hi b hb => ?_, fun all k hk => ?_⟩⟩
  · have hlt : i * width + b < rows * width := calc
      _ < i * width + width := Nat.add_lt_add_left hb _
      _ = (i + 1) * width := (Nat.succ_mul ..).symm
      _ ≤ rows * width := Nat.mul_le_mul_right _ hi
    have hq : (i * width + b) / width = i := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb, Nat.add_zero]
    have hr : (i * width + b) % width = b := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    simpa only [hq, hr] using all (i * width + b) hlt
  · exact all _ (finProdFinEquiv.symm ⟨k, hk⟩).1.isLt _ (finProdFinEquiv.symm ⟨k, hk⟩).2.isLt

/-- The native scan compares all event fields of every physical source row.
The padding and the chronological register fields are left untouched. -/
theorem exec {w : ℕ} (L : Layout) (ready : Ready L w) (mem : ℕ → ℕ) :
    ∃ y, ExecWithin w code (initial L mem) y (23 * (L.rows * L.suffix) + 2) ∧ y.mem = mem ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔ ∀ i < L.rows, ∀ b < L.suffix,
        mem (L.row i + L.chron + b) = expected L mem i b) := by
  exact scan_exec (index := index) (limit := limit) (verdict := verdict)
    (rows := L.rows) (width := L.suffix) (body := body) (ticks := 21) (Fixed L)
    (fun m i b => m (L.row i + L.chron + b) = expected L m i b)
    (initial L mem) (fun _ _ _ => rfl) rfl rfl (fun _ h => fixed_reg h limit)
    (fun hz ha j lo up => (ha.regs_eq (fixed_frame j lo up)).trans (hz j lo up))
    (step ready)

/-- The whole first layer leaves on the flip buffer only for one-row buckets. -/
theorem layerZero_side {h low side width : ℕ} {κ : Type*} [LinearOrder κ]
    (key : BitString width → κ) (c : Fin h) (hc : c.val = 0) (o : Offset low)
    (b : Fin (side + width)) :
    ((Neighbors.mask (Stationary.schedule side (Batcher.schedule key h low))
      (.inl (0, o, b))).val).testBit c.val = decide (low = 0) := by
  have hd : 0 < h + low := by have := c.isLt; omega
  have hdisp : (Batcher.displacement (h + low) 0).val = 1 := by
    simp [Batcher.displacement, hd]
  simp only [Neighbors.mask, Stationary.schedule, Batcher.schedule,
    BucketCopies.coordinates_lane, Fin.val_zero,
    hdisp, hc]
  cases low with
  | zero => decide
  | succ low =>
    have hp : 1 < 2 ^ (low + 1) := by have := Nat.two_pow_pos low; rw [pow_succ]; omega
    simp only [Nat.div_eq_of_lt hp, Nat.zero_testBit, Nat.succ_ne_zero, decide_false]

/-- Geometry of the contiguous layer-zero image in the actual four-port packet. -/
@[expose] def physical {h : ℕ} (c : Fin h) (l : Lane h) (low r k w base : ℕ) : Layout :=
  let W := Clock.tickWidth r k w + Clock.memoryWidth h low w
  let L := RelayScan.physical c low W base
  ⟨2 ^ low, L.outBase (decide (low = 0)), l.val * 2 ^ low, Clock.tickWidth r k w,
    (r + 2) * k + (w + 1), w + 1, h + low, w⟩

/-- Physical source and time-range bounds establish all scan initialization conditions. -/
theorem physical_ready {h low r k w m base : ℕ} (v : Position h)
    (hTime : Fits m (2 ^ (h + low)))
    (hMem : Fits m (base + 2 * ((cells h low + h) *
      (Clock.tickWidth r k w + Clock.memoryWidth h low w)))) :
    Ready (physical v.1 v.2 low r k w base) m := by
  let L := physical v.1 v.2 low r k w base
  let W := Clock.tickWidth r k w + Clock.memoryWidth h low w
  let slotCount := (cells h low + h) * W
  have hRange : 2 ^ low * W ≤ slotCount := Nat.mul_le_mul_right _ <|
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_right ..)
  have hSrc : Fits m (L.source + L.rows * L.width) := hMem.of_le (by
    have hSide := Nat.mul_le_mul_right slotCount (Bool.toNat_le (decide (low = 0)))
    change base + (decide (low = 0)).toNat * slotCount + 2 ^ low * W ≤ base + 2 * slotCount
    omega)
  refine ⟨Nat.add_le_add_left (Nat.le_add_right (EventOutput.probeWidth w) 3) L.raw, hSrc,
    hTime.of_le (by
      change v.2.val * 2 ^ low + 2 ^ low ≤ 2 ^ (h + low)
      rw [← Nat.succ_mul, pow_add]; exact Nat.mul_le_mul_right _ v.2.isLt),
    hSrc.of_le ((Nat.le_mul_of_pos_left W (Nat.two_pow_pos low)).trans (Nat.le_add_left ..))⟩

/-- Read the chronological probe word from a selected layer-zero row. -/
def sourceProbe {h low r k w : ℕ}
    (src : Offset low → BitString (Clock.tickWidth r k w + Clock.memoryWidth h low w))
    (o : Offset low) : BitString (EventOutput.probeWidth w) :=
  Clock.eventPart (src o ∘ Fin.castAdd (Clock.memoryWidth h low w)) ∘ Fin.castAdd 3

/-- Direct physical read of any layer-zero bit from the single occupied port side. -/
theorem source_read {h low r k w base : ℕ} (v : Position h) (hv : v.1.val = 0)
    (mem : ℕ → ℕ) (out : Bool → Clock.Port h low r k w → Bool) (o : Offset low)
    (b : Fin (Clock.tickWidth r k w + Clock.memoryWidth h low w)) :
    let W := Clock.tickWidth r k w + Clock.memoryWidth h low w
    let P := RelayScan.physical v.1 low W base
    let L := physical v.1 v.2 low r k w base
    let selected := Butterfly.selected (Neighbors.mask (Clock.physicalSchedule h low r k w)) v.1 out
    let src := FreeInput.input selected
    (∀ side s, mem (P.outBase side + ordinal s) = (out side s).toNat) →
      mem (L.row o.val + b.val) = (src o b).toNat := by
  intro W P L selected src image
  have hs := layerZero_side (Memory.sortKey (h + low) (w + 1) w)
    v.1 hv o (side := Clock.tickWidth r k w) b
  change mem (L.row o.val + b.val) =
    (out (((Neighbors.mask (Clock.physicalSchedule h low r k w)
      (.inl (0, o, b))).val).testBit v.1.val) (.inl (0, o, b))).toNat
  rw [show ((Neighbors.mask (Clock.physicalSchedule h low r k w)
    (.inl (0, o, b))).val).testBit v.1.val = _ from hs, ← image]
  have hW : L.width = W := by
    simp only [L, W, physical, Layout.width, Layout.suffix, Layout.key, Clock.tickWidth,
      Clock.memoryWidth, Memory.fields]
  rw [Layout.row, hW]
  simp only [ordinal, Fin.val_zero, Nat.zero_mul, Nat.zero_add, L, P, physical, W,
    Clock.tickWidth, Clock.memoryWidth, Memory.fields, Nat.add_assoc]

/-- The bitwise comparison is the exact layer-zero probe/key tie of the clock network. -/
theorem physical_exec {h low r k w m base : ℕ} (v : Position h) (hv : v.1.val = 0)
    (mem : ℕ → ℕ) (out : Bool → Clock.Port h low r k w → Bool) :
    let W := Clock.tickWidth r k w + Clock.memoryWidth h low w
    let P := RelayScan.physical v.1 low W base
    let L := physical v.1 v.2 low r k w base
    let selected := Butterfly.selected (Neighbors.mask (Clock.physicalSchedule h low r k w)) v.1 out
    let src := FreeInput.input selected
    Ready L m →
      (∀ b s, mem (P.outBase b + ordinal s) = (out b s).toNat) →
      ∃ y, ExecWithin m code (initial L mem) y (23 * (L.rows * L.suffix) + 2) ∧
        y.mem = mem ∧ y.regs verdict ≤ 1 ∧
        (y.regs verdict = 1 ↔ ∀ o : Offset low,
          src o ∘ Fin.natAdd (Clock.tickWidth r k w) =
            routedProbe (h + low) (w + 1) w (Batcher.row v.2 o) (sourceProbe src o)) := by
  intro W P L selected src ready image
  have probeBit (o : Offset low) (j : Fin (EventOutput.probeWidth w)) :
      mem (L.row o.val + L.raw + j.val) = (sourceProbe src o j).toNat :=
    (congrArg mem (Nat.add_assoc _ _ _)).trans <|
      source_read v hv mem out o (Fin.castAdd (Clock.memoryWidth h low w)
        (Fin.natAdd ((r + 2) * k + (w + 1)) (Fin.castAdd 3 j))) image
  have suffixBit (o : Offset low) (j : Fin (Clock.memoryWidth h low w)) :
      mem (L.row o.val + L.chron + j.val) =
        (src o (Fin.natAdd (Clock.tickWidth r k w) j)).toNat :=
    (congrArg mem (Nat.add_assoc _ _ _)).trans
      (source_read v hv mem out o (Fin.natAdd (Clock.tickWidth r k w) j) image)
  have field (o : Offset low) (j : Fin (Clock.memoryWidth h low w)) :
      expected L mem o.val j.val =
        (routedProbe (h + low) (w + 1) w (Batcher.row v.2 o) (sourceProbe src o) j).toNat := by
    rw [routedProbe_apply]
    have ht : (Batcher.row v.2 o).val = L.time + o.val := by
      change o.val + 2 ^ low * v.2.val = v.2.val * 2 ^ low + o.val
      rw [Nat.mul_comm (2 ^ low), Nat.add_comm]
    simp only [expected, show L.address = w + 1 from rfl, show L.key = w + 1 + (h + low) from rfl,
      show L.blank = w + 1 + (h + low) + (w + 1 + w + 1) from rfl, ht]
    split_ifs with ha hk hp
    · have hj : j.val + 1 < EventOutput.probeWidth w := by unfold EventOutput.probeWidth; omega
      simpa only [Nat.add_comm 1 j.val, Probe.rawBit, hj, ↓reduceDIte] using
        probeBit o ⟨j.val + 1, hj⟩
    · rfl
    · have hj : j.val - (w + 1 + (h + low)) < EventOutput.probeWidth w := by
        unfold EventOutput.probeWidth; omega
      simpa only [Probe.rawBit, hj, ↓reduceDIte] using
        probeBit o ⟨j.val - (w + 1 + (h + low)), hj⟩
    · rfl
  obtain ⟨y, he, hm, hb, hTest⟩ := exec L ready mem
  refine ⟨y, he, hm, hb, hTest.trans ⟨fun pass o => funext fun j => ?_, fun pass i hi j hj => ?_⟩⟩
  · have heq := (suffixBit o j).symm.trans ((pass o.val o.isLt j.val j.isLt).trans (field o j))
    dsimp only [Function.comp_apply]
    revert heq
    cases src o (Fin.natAdd (Clock.tickWidth r k w) j) <;>
      cases routedProbe (h + low) (w + 1) w (Batcher.row v.2 o) (sourceProbe src o) j <;>
      decide
  · exact (suffixBit ⟨i, hi⟩ ⟨j, hj⟩).trans
      ((congrArg Bool.toNat (congrFun (pass ⟨i, hi⟩) ⟨j, hj⟩)).trans (field ⟨i, hi⟩ ⟨j, hj⟩).symm)

private theorem localRows_tied {h low t r k w : ℕ} (pre : ℕ) (cap : pre + t = 2 ^ (h + low))
    (start : RowAdjacency.Row r k) (l : Lane h)
    (literal : Offset low → BitString (EventOutput.outputWidth w))
    (z : Clock.Local pre cap.le (Clock.Tick r k w) l) (o : Offset low) :
    let src := Clock.localRows pre cap start l literal z
    src o ∘ Fin.natAdd (Clock.tickWidth r k w) =
      routedProbe (h + low) (w + 1) w (Batcher.row l o) (sourceProbe src o) := by
  intro src
  have hSource : sourceProbe src o =
      Clock.field pre cap.le (@Clock.Tick.event r k w) (fun _ => literal o) l z o ∘
        Fin.castAdd 3 := by
    have hLeft : src o ∘ Fin.castAdd (Clock.memoryWidth h low w) = _ :=
      funext fun _ => Fin.append_left ..
    exact congrArg (· ∘ Fin.castAdd 3)
      ((congrArg Clock.eventPart hLeft).trans (Clock.event_pack ..))
  rw [hSource, show src o ∘ Fin.natAdd (Clock.tickWidth r k w) = _ from
    funext fun _ => Fin.append_right ..]
  exact keyedRow_readProbe (h + low) (w + 1) w (Batcher.row l o) _

/-- Split the launch row equation into its chronological literal part and the event ties
verified by the native physical scan. Both parts together imply the original equation. -/
theorem launch_iff {h low t r k w : ℕ} (pre : ℕ) (cap : pre + t = 2 ^ (h + low))
    (start : RowAdjacency.Row r k) (l : Lane h)
    (literal : Offset low → BitString (EventOutput.outputWidth w))
    (src : Offset low → BitString (Clock.tickWidth r k w + Clock.memoryWidth h low w)) :
    let z := Clock.recoverTicks pre cap.le l src
    let rows := Clock.localRows pre cap start l literal z
    rows = src ↔
      (∀ o, rows o ∘ Fin.castAdd (Clock.memoryWidth h low w) =
        src o ∘ Fin.castAdd (Clock.memoryWidth h low w)) ∧
      (∀ o, src o ∘ Fin.natAdd (Clock.tickWidth r k w) =
        routedProbe (h + low) (w + 1) w (Batcher.row l o) (sourceProbe src o)) := by
  intro z rows
  refine ⟨fun he => ⟨fun o => congrArg (fun f => f o ∘ Fin.castAdd _) he,
      fun o => he ▸ localRows_tied pre cap start l literal z o⟩,
    fun ⟨left, tie⟩ => funext fun o => funext <| Fin.addCases (congrFun (left o)) fun b => ?_⟩
  have hRaw : sourceProbe rows o = sourceProbe src o :=
    congrArg (fun word => Clock.eventPart word ∘ Fin.castAdd 3) (left o)
  have hT := localRows_tied pre cap start l literal z o
  change rows o ∘ _ = routedProbe _ _ _ _ (sourceProbe rows o) at hT
  rw [hRaw] at hT
  exact congrFun (hT.trans (tie o).symm) b

private theorem pack_readback {r k w : ℕ} (src : BitString (Clock.tickWidth r k w)) :
    Clock.pack (Clock.rowPart src) (Clock.slotPart src) (Clock.eventPart src) = src := by
  let regs := src ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)
  have hregs : RowAdjacency.packedRow (Clock.rowPart src) = regs := by
    apply BitString.blocksEquiv.injective; funext i
    change BitString.block (RowAdjacency.packedRow (Clock.rowPart src)) i = BitString.block regs i
    rw [RowAdjacency.block_packedRow]
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun b => ?_) j) i <;>
      simp only [RowAdjacency.columnAt, Fin.cases_zero, Fin.cases_succ, Clock.rowPart,
        Equiv.symm_apply_apply, regs]
  let slot := src ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.natAdd ((r + 2) * k)
  have hslot : Fin.append ((BitString.equivFin w).symm (Clock.slotPart src).2)
      (fun _ : Fin 1 => (Clock.slotPart src).1) = slot :=
    funext <| Fin.addCases
      (fun _ => by simp only [Clock.slotPart, Equiv.symm_apply_apply, Fin.append_left,
        Function.comp_apply, slot])
      (fun j => by
        obtain rfl : j = 0 := Subsingleton.elim ..
        simp only [Fin.append_right, Clock.slotPart, Function.comp_apply, slot]; rfl)
  rw [Clock.pack, hregs, hslot]
  exact funext <| Fin.addCases
    (Fin.addCases (fun _ => by simp [regs]) (fun _ => by simp [slot]))
    (fun _ => by simp [Clock.eventPart])

/-- The active chronological rows impose no additional literal comparison.
At every prefix row the start state, zero slot and issued literal must all match. -/
theorem chronological_iff {h low t r k w : ℕ} (pre : ℕ) (cap : pre + t = 2 ^ (h + low))
    (start : RowAdjacency.Row r k) (l : Lane h)
    (literal : Offset low → BitString (EventOutput.outputWidth w))
    (src : Offset low → BitString (Clock.tickWidth r k w + Clock.memoryWidth h low w)) :
    let z := Clock.recoverTicks pre cap.le l src
    let rows := Clock.localRows pre cap start l literal z
    (∀ o, rows o ∘ Fin.castAdd (Clock.memoryWidth h low w) =
      src o ∘ Fin.castAdd (Clock.memoryWidth h low w)) ↔
      ∀ o : Offset low, (Batcher.row l o).val < pre →
        src o ∘ Fin.castAdd (Clock.memoryWidth h low w) =
          Clock.pack start (false, 0) (literal o) := by
  intro z rows
  have chronological (o : Offset low) :
      rows o ∘ Fin.castAdd (Clock.memoryWidth h low w) =
        Clock.pack (Clock.field pre cap.le (@Clock.Tick.row r k w) (fun _ => start) l z o)
          (Clock.field pre cap.le (fun x : Clock.Tick r k w => x.1) (fun _ => (false, 0)) l z o)
          (Clock.field pre cap.le (@Clock.Tick.event r k w) (fun _ => literal o) l z o) :=
    funext fun _ => Fin.append_left ..
  have inactive (o : Offset low) (ho : (Batcher.row l o).val < pre) :
      rows o ∘ Fin.castAdd (Clock.memoryWidth h low w) =
        Clock.pack start (false, 0) (literal o) := by
    rw [chronological]
    simp only [Clock.field, show ¬ (pre ≤ (Batcher.row l o).val ∧
      (Batcher.row l o).val < pre + t) by omega, ↓reduceDIte]
  refine ⟨fun h o ho => (h o).symm.trans (inactive o ho), fun lit o => ?_⟩
  by_cases ho : (Batcher.row l o).val < pre
  · exact (inactive o ho).trans (lit o ho).symm
  · have ha : pre ≤ (Batcher.row l o).val ∧ (Batcher.row l o).val < pre + t :=
      ⟨Nat.le_of_not_gt ho, by have := (Batcher.row l o).isLt; omega⟩
    have hb : (Batcher.coordinates h low (Clock.position pre cap.le
        ⟨(Batcher.row l o).val - pre, by omega⟩)).2 = o := by
      rw [show Clock.position pre cap.le ⟨(Batcher.row l o).val - pre, by omega⟩ = Batcher.row l o
        from Fin.ext (by change pre + ((Batcher.row l o).val - pre) = _; omega),
        Batcher.coordinates_row]
    rw [chronological]
    simp only [Clock.field, ha.1, ha.2, and_self, ↓reduceDIte, z, Clock.recoverTicks, hb,
      Clock.Tick.row, Clock.Tick.event, pack_readback]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketEvents
