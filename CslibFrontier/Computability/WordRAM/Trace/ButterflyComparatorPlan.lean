/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorArguments
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorArguments
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.FinCases

/-!
# Native physical comparator plan from a scalar row index

A layer-major position determines the current outgoing word, the incoming
partner and the next outgoing word. One native preparation computes these
addresses, the upper/lower key order and the comparison direction in registers.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.ComparatorPlan

open Layers BitonicSort ComparatorArguments

/-- Scalar index through the layer-major comparator rectangle. -/
abbrev cursor : Fin 48 := 0
/-- Number of layer and offset positions. -/
abbrev limit : Fin 48 := 1
private abbrev size : Fin 48 := 2
private abbrev depth : Fin 48 := 3
private abbrev lowWidth : Fin 48 := 4
private abbrev laneBase : Fin 48 := 5
private abbrev wordWidth : Fin 48 := 6
/-- Width of each stationary prefix. -/
abbrev chronWidth : Fin 48 := 7
/-- Width of the sorter suffix. -/
abbrev suffixWidth : Fin 48 := 8
/-- Width of the address and timestamp key. -/
abbrev keyWidth : Fin 48 := 9
/-- Constant one. -/
abbrev one : Fin 48 := 10
/-- Constant zero. -/
abbrev zero : Fin 48 := 11
private abbrev outStay : Fin 48 := 12
private abbrev outFlip : Fin 48 := 13
private abbrev inStay : Fin 48 := 14
private abbrev inFlip : Fin 48 := 15
private abbrev outShift : Fin 48 := 16
private abbrev inShift : Fin 48 := 17
/-- Outer Boolean verdict, left unchanged by the row preparation. -/
abbrev verdict : Fin 48 := 18
private abbrev atLayer : Fin 48 := 19
private abbrev atOffset : Fin 48 := 20
private abbrev absolute : Fin 48 := 21
private abbrev nextLayer : Fin 48 := 22
/-- Current outgoing full word address. -/
abbrev own : Fin 48 := 40
/-- Incoming partner full word address. -/
abbrev peer : Fin 48 := 41
/-- Next outgoing full word address. -/
abbrev destination : Fin 48 := 42
/-- Current outgoing sorter suffix address. -/
abbrev ownSuffix : Fin 48 := 43
/-- Incoming partner sorter suffix address. -/
abbrev peerSuffix : Fin 48 := 44
/-- Next outgoing sorter suffix address. -/
abbrev destSuffix : Fin 48 := 45
/-- Address of the upper word's key. -/
abbrev firstKey : Fin 48 := 46
/-- Address of the lower word's key. -/
abbrev secondKey : Fin 48 := 47

private def metadata : Fin 16 → Fin 48 :=
  ![atLayer, depth, lowWidth, absolute, atOffset, one, zero, 23, 24, 25, 26, 27, 28, 29, 30, 31]

/-- Live-stage flag. -/
abbrev active : Fin 48 := 26
private abbrev upper : Fin 48 := 27
/-- Ascending direction flag. -/
abbrev ascending : Fin 48 := 28
private abbrev partner : Fin 48 := 29

private inductive Port
  | own | peer | destination

private def address (kind : Port) : Fin 16 → Fin 48 :=
  let incoming : Bool := match kind with | .peer => true | _ => false
  let time := match kind with | .destination => nextLayer | _ => atLayer
  let addr := match kind with | .own => own | .peer => peer | .destination => destination
  ![depth, size, if incoming then inShift else outShift, time,
    if incoming then partner else atOffset, wordWidth,
    if incoming then inStay else outStay, if incoming then inFlip else outFlip,
    32, 33, 34, addr, 35, 36, 37, 38]

private def locate : Code .exact 48 :=
  ram_exact[atLayer ← cursor / size; atOffset ← cursor % size;
    absolute ← laneBase + atOffset; nextLayer ← atLayer + one]

private def finish : Code .exact 48 :=
  .seq (ram_exact[ownSuffix ← own + chronWidth; peerSuffix ← peer + chronWidth;
    destSuffix ← destination + chronWidth]) <|
  .branch (.eq upper zero)
    (ram_exact[firstKey ← peerSuffix; secondKey ← ownSuffix])
    (ram_exact[firstKey ← ownSuffix; secondKey ← peerSuffix])

/-- The complete row preparation, including the address of the next output layer. -/
def code : Code .exact 48 :=
  .seq locate <| .seq (ComparatorArguments.code.rename metadata) <|
  .seq (Address.code.rename (address .own)) <|
  .seq (Address.code.rename (address .peer)) <|
  .seq (Address.code.rename (address .destination)) finish

open Clock

/-- Fixed geometry and otherwise arbitrary scratch for the scalar comparator cursor. -/
@[expose] def initial {h : ℕ} (v : Position h) (low r k w base index : ℕ)
    (ok : Bool) (mem : ℕ → ℕ) : Data 48 :=
  let W := tickWidth r k w + memoryWidth h low w
  let P := RelayScan.physical v.1 low W base
  ⟨![index, (h + low) * (h + low) * 2 ^ low, 2 ^ low, h + low, low, v.2.val * 2 ^ low,
    W, tickWidth r k w, memoryWidth h low w, w + 1 + (h + low), 1, 0,
    P.outBase false, P.outBase true, P.incBase false, P.incBase true,
    v.1.val + low, ((finRotate _).symm v.1).val + low, ok.toNat, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

/-- A reusable row-call frame. Scratch and the memory outside the port image are unrestricted. -/
@[expose] def Ready {h : ℕ} (v : Position h) (low r k w base : ℕ) (x : Data 48) : Prop :=
  ∀ j : Fin 48, 1 ≤ j.val → j.val ≤ 17 →
    x.regs j = (initial v low r k w base 0 true x.mem).regs j

private theorem arg {h low r k w base : ℕ} {v : Position h} {x : Data 48}
    (H : Ready v low r k w base x) (j : Fin 48)
    (h₁ : 1 ≤ j.val := by decide) (h₂ : j.val ≤ 17 := by decide) :
    x.regs j = (initial v low r k w base 0 true x.mem).regs j := H j h₁ h₂

private theorem preserve : ∀ j : Fin 48, j.val ≤ 18 → code.Preserves j := by decide

/-- The plan does not modify persistent geometry or the outer loop state. -/
theorem ready_after {h low r k w base m T : ℕ} {v : Position h} {x y : Data 48}
    (H : Ready v low r k w base x) (run : ExecWithin m code x y T) : Ready v low r k w base y :=
  fun j hj hk => (run.regs_eq (preserve j (by omega))).trans (H j hj hk)

/-- The register bounding and bit geometry needed by the plan. -/
structure Bounds (h low r k w base m : ℕ) : Prop where
  /-- The complete absolute row range fits. -/
  time : Fits m (2 ^ (h + low))
  /-- All four physical port buffers and the direction arithmetic fit. -/
  memory : Fits m (base + 4 * ((SlotDirection.cells h low + h) *
    (tickWidth r k w + memoryWidth h low w)) + 2 * (h + low))
  /-- All layer and offset indices fit. -/
  rows : Fits m ((h + low) * (h + low) * 2 ^ low)
  /-- The terminal layer number fits. -/
  layer : Fits m ((h + low) * (h + low))

/-- The ordinary physical packet bound also bounds both comparator counters. -/
theorem bounds_of_room (h low r k w base m : ℕ) (hTime : Fits m (2 ^ (h + low)))
    (hMemory : Fits m (base + 4 * ((SlotDirection.cells h low + h) *
      (tickWidth r k w + memoryWidth h low w)) + 2 * (h + low))) :
    Bounds h low r k w base m := by
  have hSize := Nat.two_pow_pos low
  have hWidth : 0 < tickWidth r k w + memoryWidth h low w := by
    change 0 < ((r + 2) * k + (w + 1) + (w + 1 + w + 1 + 3)) + memoryWidth h low w
    omega
  have hCount : (h + low) * (h + low) * 2 ^ low ≤
      (SlotDirection.cells h low + h) * (tickWidth r k w + memoryWidth h low w) := calc
    _ ≤ SlotDirection.cells h low := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ ≤ SlotDirection.cells h low + h := Nat.le_add_right ..
    _ ≤ _ := Nat.le_mul_of_pos_right _ hWidth
  have hRows := hMemory.of_le (hCount.trans (by omega))
  exact ⟨hTime, hMemory, hRows, hRows.of_le (Nat.le_mul_of_pos_right _ hSize)⟩

private theorem locate_exec {h low r k w base m : ℕ} {v : Position h} (x : Data 48)
    (H : Ready v low r k w base x) (B : Bounds h low r k w base m)
    (t : Fin ((h + low) * (h + low))) (o : Offset low)
    (ht : x.regs cursor / 2 ^ low = t.val) (ho : x.regs cursor % 2 ^ low = o.val) :
    ∃ y, ExecWithin m locate x y 4 ∧ y.mem = x.mem ∧
      y.regs atLayer = t.val ∧ y.regs atOffset = o.val ∧
      y.regs absolute = (Batcher.row v.2 o).val ∧ y.regs nextLayer = t.succ.val := by
  have rSize : x.regs size = 2 ^ low := arg H size
  have rLane : x.regs laneBase = v.2.val * 2 ^ low := arg H laneBase
  have rOne : x.regs one = 1 := arg H one
  have hRow : (Batcher.row v.2 o).val = v.2.val * 2 ^ low + o.val := by
    change o.val + 2 ^ low * v.2.val = v.2.val * 2 ^ low + o.val
    rw [Nat.mul_comm (2 ^ low), Nat.add_comm]
  have hTime := B.time.of_le (Batcher.row v.2 o).isLt.le
  rw [hRow] at hTime
  have hLayer := B.layer.of_le t.isLt.le
  have hNext := B.layer.of_le t.isLt
  have hOffset := B.time.of_le (o.isLt.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  apply WP.exists_execWithin
  wram_exec [locate, rSize, rLane, rOne, ht, ho, Nat.two_pow_pos low, hTime, hLayer,
    hNext, hOffset]
  wram_simp [hRow, Fin.val_succ]

private theorem metadata_exec {h low r k w base m : ℕ} {v : Position h} (x : Data 48)
    (H : Ready v low r k w base x) (B : Bounds h low r k w base m)
    (t : Fin ((h + low) * (h + low))) (o : Offset low)
    (ht : x.regs atLayer = t.val) (ho : x.regs atOffset = o.val)
    (hi : x.regs absolute = (Batcher.row v.2 o).val) :
    let d := h + low
    let s := t.val / d
    let j := t.val % d
    let e := s - j
    let P := physicalSchedule h low r k w
    ∃ y, ExecWithin m (ComparatorArguments.code.rename metadata) x y 20 ∧ y.mem = x.mem ∧
      y.regs active = (decide (j ≤ s ∧ s < d)).toNat ∧
      y.regs upper = ((Batcher.row v.2 o).val.testBit e).toNat ∧
      y.regs ascending = (dirFn d true (s + 1) (BitonicSort.low e (Batcher.row v.2 o).val)).toNat ∧
      y.regs partner = (P.offset t o).val := by
  intro d s j e P
  have args : ComparatorArguments.Args d low (Batcher.row v.2 o).val t.val o.val
      (x.comap metadata) := fun q hq => by
    obtain ⟨q', rfl⟩ : ∃ q' : Fin 7, q = Fin.castAdd 9 q' := ⟨⟨q.val, by omega⟩, Fin.ext rfl⟩
    fin_cases q'
    · exact ht
    · exact arg H depth
    · exact arg H lowWidth
    · exact hi
    · exact ho
    · exact arg H one
    · exact arg H zero
  apply WP.exists_execWithin
  wram_call (ComparatorArguments.exec_from t (Batcher.row v.2 o) o (by omega)
      (x.comap metadata) args B.time B.layer)
    renamed (by decide) with b ⟨⟨hm, ha, hh, hu, hp⟩, _⟩
  exact ⟨le_rfl, hm, ha, hh, hu, hp.trans (ComparatorArguments.partner_eq t o).symm⟩

private def sideCursor {h : ℕ} (v : Position h) (kind : Port) : Fin h :=
  match kind with | .peer => (finRotate _).symm v.1 | _ => v.1

private def sideBase (P : RelayScan.Layout) (kind : Port) : Bool → ℕ :=
  match kind with | .peer => P.incBase | _ => P.outBase

private def sideLayer {d : ℕ} (t : Fin (d * d)) (kind : Port) : Fin (d * d + 1) :=
  match kind with | .destination => t.succ | _ => t.castSucc

private noncomputable def sideOffset {h low r k w : ℕ} (t : Fin ((h + low) * (h + low)))
    (o : Offset low) (kind : Port) : Offset low :=
  match kind with | .peer => (physicalSchedule h low r k w).offset t o | _ => o

private def sideResult (kind : Port) : Fin 48 :=
  match kind with | .own => own | .peer => peer | .destination => destination

private theorem address_exec {h low r k w base m : ℕ} {v : Position h} (x : Data 48)
    (H : Ready v low r k w base x) (B : Bounds h low r k w base m)
    (t : Fin ((h + low) * (h + low))) (o : Offset low) (kind : Port)
    (ht : x.regs atLayer = t.val) (ho : x.regs atOffset = o.val)
    (hn : x.regs nextLayer = t.succ.val)
    (hmate : x.regs partner = ((physicalSchedule h low r k w).offset t o).val) :
    let p := physicalSchedule h low r k w
    let W := tickWidth r k w + memoryWidth h low w
    let P := RelayScan.physical v.1 low W base
    let c := sideCursor v kind
    let src := sideBase P kind
    let l := sideLayer t kind
    let i := sideOffset (r := r) (k := k) (w := w) t o kind
    ∃ y, ExecWithin m (Address.code.rename (address kind)) x y 14 ∧ y.mem = x.mem ∧
      y.regs (sideResult kind) = BucketCompare.wordBase p c src l i ∧
      Fits m (y.regs (sideResult kind) + W) := by
  intro p W P c src l i
  have hd : 0 < h + low := by have := v.1.isLt; omega
  have hW : 0 < W := by
    change 0 < ((r + 2) * k + (w + 1) + (w + 1 + w + 1 + 3)) + memoryWidth h low w
    omega
  have hCur := c.isLt
  have hShift := B.memory.of_le (by omega :
    h + low + (c.val + low) ≤ base + 4 * P.slots + 2 * (h + low))
  have hLayer := B.layer.of_le (show l.val ≤ (h + low) * (h + low) by have := l.isLt; omega)
  have hStamp : (l.val * 2 ^ low + i.val) * W + W ≤ P.slots := calc
    _ = ((l.val * 2 ^ low + i.val) + 1) * W := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by
      have hf : l.val * 2 ^ low + i.val < SlotDirection.cells h low := calc
        _ < l.val * 2 ^ low + 2 ^ low := Nat.add_lt_add_left i.isLt _
        _ = (l.val + 1) * 2 ^ low := (Nat.succ_mul ..).symm
        _ ≤ _ := Nat.mul_le_mul_right _ l.isLt
      omega)
  have portFit (b : Bool) : src b + P.slots ≤ base + 4 * P.slots + 2 * (h + low) := by
    let q := match kind with | .peer => 2 + b.toNat | _ => b.toNat
    have he : src b = base + q * P.slots := by cases kind <;> rfl
    have hq : q + 1 ≤ 4 := by cases kind <;> cases b <;> decide
    rw [he, Nat.add_assoc, ← Nat.succ_mul]
    calc
      _ ≤ base + 4 * P.slots := Nat.add_le_add_left (Nat.mul_le_mul_right _ hq) _
      _ ≤ _ := Nat.le_add_right ..
  have hEnd (b : Bool) : Fits m (src b + ((l.val * 2 ^ low + i.val) * W + W)) :=
    B.memory.of_le ((Nat.add_le_add_left hStamp _).trans (portFit b))
  have aArgs : Address.Args (h + low) low c.val l.val i.val W src (x.comap (address kind)) :=
    fun q hq => by
      obtain ⟨q', rfl⟩ : ∃ q' : Fin 8, q = Fin.castAdd 8 q' := ⟨⟨q.val, by omega⟩, Fin.ext rfl⟩
      fin_cases q'
      · cases kind <;> exact arg H depth
      · cases kind <;> exact arg H size
      · cases kind <;> first | exact arg H outShift | exact arg H inShift
      · cases kind <;> first | exact ht | exact hn
      · cases kind <;> first | exact ho | exact hmate
      · cases kind <;> exact arg H wordWidth
      · cases kind <;> first | exact arg H outStay | exact arg H inStay
      · cases kind <;> first | exact arg H outFlip | exact arg H inFlip
  apply WP.exists_execWithin
  wram_call (Address.exec_from src (x.comap (address kind)) aArgs hd hW hLayer hShift
      (fun b => (hEnd b).of_le (by omega)))
    renamed (by cases kind <;> decide) with y ⟨⟨hm, hr⟩, _⟩
  have hWord : Address.word (h + low) low c.val l.val i.val W src =
      BucketCompare.wordBase p c src l i :=
    Address.word_eq (Memory.sortKey (h + low) (w + 1) w) c src l i
  have hRes : y.regs (sideResult kind) = Address.word (h + low) low c.val l.val i.val W src := by
    cases kind <;> exact hr
  refine ⟨le_rfl, hm, hRes.trans hWord, ?_⟩
  rw [hRes, Address.word, Nat.add_assoc]
  exact hEnd _

/-- Per-row initialized geometry and comparator selection, extracted from the actual ports. -/
structure Args {h : ℕ} (v : Position h) (low r k w base : ℕ)
    (t : Fin ((h + low) * (h + low))) (o : Offset low) (y : Data 48) : Prop where
  /-- The current outgoing word in the schedule. -/
  own : y.regs ComparatorPlan.own =
    let p := physicalSchedule h low r k w
    let P := RelayScan.physical v.1 low (tickWidth r k w + memoryWidth h low w) base
    BucketCompare.wordBase p v.1 P.outBase t.castSucc o
  /-- The incoming word comes from the real partner offset. -/
  peer : y.regs ComparatorPlan.peer =
    let p := physicalSchedule h low r k w
    let P := RelayScan.physical v.1 low (tickWidth r k w + memoryWidth h low w) base
    BucketCompare.wordBase p ((finRotate _).symm v.1) P.incBase t.castSucc (p.offset t o)
  /-- The next emitted word. -/
  destination : y.regs ComparatorPlan.destination =
    let p := physicalSchedule h low r k w
    let P := RelayScan.physical v.1 low (tickWidth r k w + memoryWidth h low w) base
    BucketCompare.wordBase p v.1 P.outBase t.succ o
  /-- The three suffix bases follow the stationary field. -/
  ownSuffix : y.regs ComparatorPlan.ownSuffix = y.regs ComparatorPlan.own + tickWidth r k w
  /-- The incoming suffix follows its own stationary field. -/
  peerSuffix : y.regs ComparatorPlan.peerSuffix = y.regs ComparatorPlan.peer + tickWidth r k w
  /-- The destination suffix follows the stationary field. -/
  destSuffix : y.regs ComparatorPlan.destSuffix =
    y.regs ComparatorPlan.destination + tickWidth r k w
  /-- The upper key is the first comparison operand. -/
  firstKey : y.regs ComparatorPlan.firstKey =
    if (Batcher.row v.2 o).val.testBit (t.val / (h + low) - t.val % (h + low)) then
      y.regs ComparatorPlan.ownSuffix else y.regs ComparatorPlan.peerSuffix
  /-- The lower key is the second comparison operand. -/
  secondKey : y.regs ComparatorPlan.secondKey =
    if (Batcher.row v.2 o).val.testBit (t.val / (h + low) - t.val % (h + low)) then
      y.regs ComparatorPlan.peerSuffix else y.regs ComparatorPlan.ownSuffix
  /-- The rectangular slot is live exactly at the normal Batcher comparisons. -/
  live : y.regs ComparatorPlan.active =
    (decide (t.val % (h + low) ≤ t.val / (h + low) ∧ t.val / (h + low) < h + low)).toNat
  /-- The direction is the actual scheduled comparison direction. -/
  direction : y.regs ComparatorPlan.ascending =
    (dirFn (h + low) true (t.val / (h + low) + 1)
      (BitonicSort.low (t.val / (h + low) - t.val % (h + low)) (Batcher.row v.2 o).val)).toNat

/-- A fixed number of native steps initializes the actual comparator arguments. -/
theorem exec {h low r k w base m : ℕ} {v : Position h} (x : Data 48)
    (H : Ready v low r k w base x) (B : Bounds h low r k w base m)
    (t : Fin ((h + low) * (h + low))) (o : Offset low)
    (ht : x.regs cursor / 2 ^ low = t.val) (ho : x.regs cursor % 2 ^ low = o.val) :
    ∃ y, ExecWithin m code x y 74 ∧ y.mem = x.mem ∧
      y.regs cursor = x.regs cursor ∧ y.regs verdict = x.regs verdict ∧
      Ready v low r k w base y ∧ Args v low r k w base t o y := by
  have hReady : ∀ {z y : Data 48} {c : Code .exact 48} {T : ℕ},
      Ready v low r k w base z → ExecWithin m c z y T →
      (∀ j : Fin 48, j.val ≤ 17 → c.Preserves j) → Ready v low r k w base y :=
    fun R run hp j hj hk => (run.regs_eq (hp j hk)).trans (R j hj hk)
  have cap {n : ℕ} (h : Fits m (n + (tickWidth r k w + memoryWidth h low w))) :
      Fits m (n + tickWidth r k w) := h.of_le (Nat.add_le_add_left (Nat.le_add_right ..) _)
  apply WP.exists_execWithin
  unfold code
  wram_call (locate_exec x H B t o ht ho) with a ⟨ham, hal, hao, hai, han⟩
  have aReady := hReady H ‹ExecWithin m locate x a 4› (by decide)
  wram_call (metadata_exec a aReady B t o hal hao hai) with b ⟨hbm, bRun, bHigh, bDir, bOff⟩
  have bReady := hReady aReady ‹ExecWithin m _ a b 20› (by decide)
  wram_call (address_exec b bReady B t o .own (by regs_frame) (by regs_frame)
      (by regs_frame) bOff) with u ⟨hum, hua, hue⟩
  have uReady := hReady bReady ‹ExecWithin m _ b u 14› (by decide)
  wram_call (address_exec u uReady B t o .peer (by regs_frame) (by regs_frame)
      (by regs_frame) (by regs_frame)) with s ⟨hsm, hsb, hse⟩
  have sReady := hReady uReady ‹ExecWithin m _ u s 14› (by decide)
  wram_call (address_exec s sReady B t o .destination (by regs_frame) (by regs_frame)
      (by regs_frame) (by regs_frame)) with z ⟨hzm, hzc, hze⟩
  have zReady := hReady sReady ‹ExecWithin m _ s z 14› (by decide)
  dsimp only [sideResult, sideCursor, sideBase, sideLayer, sideOffset] at hua hue hsb hse hzc hze
  have hChron : z.regs chronWidth = tickWidth r k w := arg zReady chronWidth
  have hZero : z.regs zero = 0 := arg zReady zero
  have za : z.regs own = _ := (by regs_frame : z.regs own = u.regs own).trans hua
  have zb : z.regs peer = _ := (by regs_frame : z.regs peer = s.regs peer).trans hsb
  have hfitO : Fits m (z.regs own + tickWidth r k w) := by rw [za, ← hua]; exact cap hue
  have hfitP : Fits m (z.regs peer + tickWidth r k w) := by rw [zb, ← hsb]; exact cap hse
  have hfitD : Fits m (z.regs destination + tickWidth r k w) := cap hze
  have zHigh : z.regs upper = ((Batcher.row v.2 o).val.testBit
      (t.val / (h + low) - t.val % (h + low))).toNat := by regs_frame
  cases hFlag : (Batcher.row v.2 o).val.testBit (t.val / (h + low) - t.val % (h + low))
  all_goals
    rw [hFlag] at zHigh
    wram_exec [finish, hChron, hZero, zHigh, hfitO, hfitP, hfitD]
    refine ⟨hzm.trans (hsm.trans (hum.trans (hbm.trans ham))),
      by wram_simp; regs_frame, by wram_simp; regs_frame,
      fun j hj hk => by
        have ne (r : Fin 48) (hr : 17 < r.val := by decide) : j ≠ r := Fin.ne_of_val_ne (by omega)
        simp only [Data.set_regs, Function.update_of_ne (ne secondKey),
          Function.update_of_ne (ne firstKey), Function.update_of_ne (ne destSuffix),
          Function.update_of_ne (ne peerSuffix), Function.update_of_ne (ne ownSuffix)]
        exact zReady j hj hk,
      ⟨by wram_simp [za], by wram_simp [zb], by wram_simp [hzc],
        by wram_simp, by wram_simp, by wram_simp,
        by wram_simp [hFlag, Bool.false_eq_true], by wram_simp [hFlag, Bool.false_eq_true],
        by wram_simp; regs_frame, by wram_simp; regs_frame⟩⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.ComparatorPlan
