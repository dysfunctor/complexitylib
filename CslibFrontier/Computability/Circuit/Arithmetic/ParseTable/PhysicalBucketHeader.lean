/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketBorderClock
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketProgramInput
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLaunch
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLiterals
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketReplay
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketTerminal
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalAllColumns
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnReplay
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnSweep
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalEventCaller
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalGeometry
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalPrepare
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalProbe
import all CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryLocate
import all CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryRead
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorLoop
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorPlan
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyNativeWeightedBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan
import all CslibFrontier.Computability.WordRAM.Trace.ButterflySlotDirection

/-!
# Register bounds for the private weighted bucket

The initial header holds the fixed read-only launch, comparator, chronological
and sorted-memory templates. The estimates follow their physical row and tape
addresses, including the comparison and probe constants.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Layers Clock Chronological RowAdjacency

private theorem join_le {r s cap : ℕ} {f : Fin r → ℕ} {g : Fin s → ℕ}
    (hf : ∀ i, f i ≤ cap) (hg : ∀ i, g i ≤ cap) :
    ∀ i, Fin.addCases f g i ≤ cap := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa only [Fin.addCases_left] using hf j
  · intro j
    simpa only [Fin.addCases_right] using hg j

private theorem pair_le {r s cap : ℕ} {x : Data r} {y : Data s}
    (hx : ∀ i, x.regs i ≤ cap) (hy : ∀ i, y.regs i ≤ cap) :
    ∀ i, (BucketLaunch.pair x y).regs i ≤ cap :=
  join_le hx hy

private theorem vecCons_le {s a cap : ℕ} {f : Fin s → ℕ} (ha : a ≤ cap)
    (hf : ∀ i, f i ≤ cap) : ∀ i, Matrix.vecCons a f i ≤ cap := by
  intro i
  refine Fin.cases ha ?_ i
  intro j
  simpa only [Matrix.cons_val_succ] using hf j

private theorem vecEmpty_le (cap : ℕ) : ∀ i : Fin 0, (![] : Fin 0 → ℕ) i ≤ cap :=
  fun i => i.elim0

private theorem const_le {s a cap : ℕ} (ha : a ≤ cap) :
    ∀ _ : Fin s, a ≤ cap :=
  fun _ => ha

private theorem snoc_le {s a cap : ℕ} {f : Fin s → ℕ} (ha : a ≤ cap)
    (hf : ∀ i, f i ≤ cap) : ∀ i, Fin.snoc (α := fun _ => ℕ) f a i ≤ cap := by
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simpa only [Fin.snoc_last] using ha
  · intro j
    simpa only [Fin.snoc_castSucc] using hf j

private theorem set_le {s a cap : ℕ} {x : Data s} {j : Fin s} (ha : a ≤ cap)
    (hx : ∀ i, x.regs i ≤ cap) : ∀ i, (x.set j a).regs i ≤ cap := by
  intro i
  by_cases hij : i = j
  · subst i
    simpa only [Data.set_regs_self] using ha
  · simpa only [Data.set_regs, Function.update_of_ne hij] using hx i

/-- Bounds for the concrete launch and comparator seed registers, including
the packed advice cursor even when the bucket contains no such rows. -/
private theorem prefix_registers_le {h low t r k w : ℕ} (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (mem : ℕ → ℕ)
    (cover : advice.length + t ≤ 2 ^ (h + low)) :
    let W := tickWidth r k w + memoryWidth h low w
    let D := inputPortSize h low r k w
    let P := RelayScan.physical v.1 low W inputBase
    let E := BucketEvents.physical v.1 v.2 low r k w inputBase
    let pre := (Clock.literals h low t advice).length
    let G := BucketLiterals.Scan.physical v low r k w inputBase pre
    let pad := 2 ^ (h + low) - (advice.length + t)
    let plen := (r + 2) * k + (w + 1)
    let L : BucketLiterals.Layout :=
      ⟨inputFixed h low r k w, plen, pad, plen + 1 + (w + 1), w,
        pad + LiteralSlices.cut pad advice.length E.time, inputClip h low r k w⟩
    let copies := P.outBase true + SlotDirection.cells h low * W
    let last := P.outBase false + (SlotDirection.cells h low - 1) * W
    let data := BucketLaunch.pair (BucketLaunch.initial P (h * W) copies last E G L mem)
      (ComparatorLoop.initial v low r k w inputBase mem)
    ∀ i, data.regs i ≤ inputBase + 5 * D + 2 * (h + low) + 2 ^ (h + low) := by
  intro W D P E pre G pad plen L copies last data
  let d := h + low
  let C := SlotDirection.cells h low
  let S := 2 ^ low
  let cap := inputBase + 5 * D + 2 * d + 2 ^ d
  have hW : 1 ≤ W := by dsimp only [W, Clock.tickWidth]; omega
  have hS : S ≤ C := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hRow : S * W ≤ D := Nat.mul_le_mul_right _ (hS.trans (Nat.le_add_right _ _))
  have hCW : C * W ≤ D := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hCarry : h * W ≤ D := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hWidth : W ≤ D := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos low)).trans hRow
  have hCells : C ≤ D := (Nat.le_mul_of_pos_right _ hW).trans hCW
  have hCount : d * d * S ≤ C := by
    change _ ≤ (d * d + 1) * S
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hTime : v.2.val * S ≤ 2 ^ d := by
    dsimp only [d]
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ v.2.isLt.le
  have hd : v.1.val ≤ d := by have := v.1.isLt; omega
  have hp : ((finRotate _).symm v.1).val ≤ d := by have := ((finRotate _).symm v.1).isLt; omega
  have hPad : pad + LiteralSlices.cut pad advice.length E.time ≤ 2 ^ d := calc
    _ ≤ pad + advice.length := Nat.add_le_add_left (Nat.min_le_left ..) _
    _ ≤ 2 ^ d := by
      change advice.length + t ≤ 2 ^ d at cover
      change 2 ^ d - (advice.length + t) + advice.length ≤ _
      omega
  have hEW : E.width = W := rfl
  have hSuffix : E.suffix ≤ W := hEW ▸ Nat.le_add_left ..
  have hChron : G.chron ≤ W := hEW ▸ Nat.le_add_right E.chron E.suffix
  have hEvent : E.rows * E.suffix ≤ D := (Nat.mul_le_mul_left S hSuffix).trans hRow
  have hLit : G.rows * G.chron ≤ D := by
    exact (Nat.mul_le_mul (Nat.min_le_left ..) hChron).trans hRow
  have hSrc : E.source ≤ inputBase + D := by
    change inputBase + (decide (low = 0)).toNat * D ≤ _
    simpa only [Nat.one_mul] using Nat.add_le_add_left
      (Nat.mul_le_mul_right D (Bool.toNat_le (decide (low = 0)))) inputBase
  have hRaw : plen + 1 + (w + 1) + w ≤ W := by
    dsimp only [plen, W, Clock.tickWidth, EventOutput.outputWidth, EventOutput.probeWidth]
    omega
  have hDepth : w + 1 + d ≤ W := by
    dsimp only [d, W, Clock.memoryWidth]
    omega
  have hBlank : E.blank ≤ E.suffix := by
    dsimp only [E, BucketEvents.physical, BucketEvents.Layout.blank, BucketEvents.Layout.suffix]
    omega
  have hKey : E.key ≤ E.blank := Nat.le_add_right ..
  have hEt : E.time ≤ 2 ^ d := hTime
  have hEa : E.address = w + 1 := rfl
  have hEr : E.raw = plen := rfl
  have hEc : E.chron = tickWidth r k w := rfl
  have hGs : G.source ≤ inputBase + D := hSrc
  have hGt : G.time ≤ 2 ^ d := hTime
  have hGw : G.stride = W := hEW
  have hTick : tickWidth r k w ≤ W := Nat.le_add_right ..
  have hMem : memoryWidth h low w ≤ W := Nat.le_add_left ..
  have hOut (b : Bool) : P.outBase b = inputBase + b.toNat * D := rfl
  have hInc (b : Bool) : P.incBase b = inputBase + (2 + b.toNat) * D := rfl
  have hSlotWord : (SlotDirection.cells h low + h) * W = D := rfl
  have hOneCap : 1 ≤ cap := (by decide : 1 ≤ inputBase).trans
    ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hLast : (C - 1) * W ≤ D :=
    (Nat.mul_le_mul_right W (Nat.sub_le C 1)).trans hCW
  have hClip : inputClip h low r k w ≤ inputBase + 5 * D := by
    change inputBase + 4 * D + plen ≤ _
    omega
  change ∀ i, (BucketLaunch.pair (BucketLaunch.initial P (h * W) copies last E G L mem)
    (ComparatorLoop.initial v low r k w inputBase mem)).regs i ≤ cap
  rw [BucketLaunch.initial, ComparatorLoop.initial]
  refine pair_le (r := 82) (s := 81)
    (pair_le (r := 35) (s := 47) (join_le (r := 25) (s := 10) ?_ ?_)
      (pair_le (r := 22) (s := 25) ?_ (join_le (r := 14) (s := 11) ?_ ?_)))
    (pair_le (r := 48) (s := 33) ?_ (fun _ => Nat.zero_le _))
  all_goals
    try dsimp only [RelayScan.initial, BucketCopies.initial, BucketEvents.initial,
      BucketLiterals.initial, ComparatorPlan.initial]
  repeat' first
      | exact vecEmpty_le _
      | refine vecCons_le ?_ ?_
  all_goals
    first
    | exact Nat.zero_le _
    | exact hOneCap
    | simp only [cap, L, copies, last, hOut, hInc, hEa, hEr, hEc, hGw, hEW,
        BucketLiterals.Layout.commandStart, inputFixed, Bool.toNat, Bool.cond_false, Bool.cond_true,
        Nat.zero_mul, Nat.one_mul, Nat.add_zero]
      try dsimp only [P, RelayScan.physical, Bool.toNat, Bool.cond_false, Bool.cond_true]
      try simp only [hSlotWord]
      first | omega | (dsimp only [d, S, C, D, W] at *; omega)

local macro "bound_vector" : tactic =>
  `(tactic| (
    repeat' first
      | exact vecEmpty_le _
      | refine vecCons_le ?_ ?_
      | exact const_le (Nat.zero_le _)
    all_goals first | assumption | exact Nat.zero_le _ | omega
  ))

private theorem scan_le {cap : ℕ} (base width : ℕ) (mem : ℕ → ℕ)
    (hRoom : base + width ≤ cap) (hConst : 2 ≤ cap) :
    ∀ i, (PackedFieldScan.initial base width mem).regs i ≤ cap := by
  change ∀ i, (![base + width, width, 0, 1, 2, 0, 0, 1] : Fin 8 → ℕ) i ≤ cap
  bound_vector

private theorem operand_le {cap : ℕ} (r k w i : ℕ) (mem : ℕ → ℕ)
    (hIndex : i ≤ cap) (hConst : 2 ≤ cap) (hR : r ≤ cap) (hK : k ≤ cap) (hW : 2 ^ w ≤ cap) :
    ∀ j, (Operand.initial 0 i r k w mem).regs j ≤ cap := by
  rw [Operand.initial]
  apply set_le hIndex
  change ∀ j, (![0, 0, r, k, 2 ^ w, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
    Fin 18 → ℕ) j ≤ cap
  bound_vector

private theorem sweep_le {r cap : ℕ} (N : ℕ) (seed : Data r)
    (hN : N ≤ cap) (hOne : 1 ≤ cap) (hSeed : ∀ j, seed.regs j ≤ cap) :
    ∀ j, (OffsetSweep.initial N seed ⟨fun _ => 0, seed.mem⟩).regs j ≤ cap := by
  rw [OffsetSweep.initial]
  refine pair_le (r := 4 + r) (s := r) (pair_le (r := 4) (s := r) ?_ hSeed)
    (fun _ => Nat.zero_le _)
  change ∀ j, (![0, N, 1, 1] : Fin 4 → ℕ) j ≤ cap
  bound_vector

private theorem datapath_template_le {w cap : ℕ} (mem : ℕ → ℕ)
    (hConst : 23 ≤ cap) (hWidth : w ≤ cap) (hWord : 2 ^ w ≤ cap) :
    ∀ i, (Datapath.Install.template w mem).regs i ≤ cap := by
  rw [Datapath.Install.template, Datapath.initial]
  apply pair_le (r := 26) (s := 25)
  · rw [Action.Clocked.initial]
    apply pair_le (r := 23) (s := 3)
    · dsimp only [Action.initial, Bool.toNat]
      bound_vector
    · change ∀ i, (![0, 0, 2] : Fin 3 → ℕ) i ≤ cap
      bound_vector
  · rw [Arithmetic.Clocked.initial]
    apply pair_le (r := 24) (s := 1)
    · dsimp only [Arithmetic.initial]
      bound_vector
    · exact fun _ => Nat.zero_le _

private theorem prepare_template_le {r k w cap : ℕ} (dispatch : Fetch.Backend) (mem : ℕ → ℕ)
    (hA : dispatch.argA ≤ cap) (hB : dispatch.argB ≤ cap)
    (hConst : 23 ≤ cap) (hR : r ≤ cap) (hKK : 2 * k ≤ cap)
    (hWide : w + 1 ≤ cap) (hWord : 2 ^ w ≤ cap) :
    ∀ i, (Prepare.initialWith dispatch r k w 0 0 mem).regs i ≤ cap := by
  have hk : k ≤ cap := by omega
  have hc : 2 ≤ cap := by omega
  have ho : ∀ j, (Operand.Fetched.initialWith dispatch 0 r k w mem).regs j ≤ cap := by
    rw [Operand.Fetched.initialWith, Fetch.FromRow.initialWith, Nat.zero_add]
    apply pair_le (r := 15) (s := 18)
    · apply pair_le (r := 8) (s := 7) (scan_le k k mem (by omega) hc)
      dsimp only [Fetch.Backend.initial]
      bound_vector
    · exact operand_le r k w 0 mem (Nat.zero_le _) hc hR hk hWord
  rw [Prepare.initialWith, Prepare.gatherInputWith, Prepare.gathered]
  apply pair_le (r := 126) (s := 51)
  · refine pair_le (r := 16) (s := 110) ?_
      (pair_le (r := 33) (s := 77) ho (pair_le (r := 33) (s := 44) ho
        (pair_le (r := 33) (s := 11) ho ?_)))
    · rw [Header.initial, Nat.zero_add]
      exact pair_le (r := 8) (s := 8) (scan_le 0 k mem (by omega) hc)
        (scan_le k k mem (by omega) hc)
    · rw [Operand.Slot.initial]
      apply pair_le (r := 8) (s := 3) (scan_le 0 (w + 1) mem (by omega) hc)
      change ∀ j, (![2 ^ w, 0, 0] : Fin 3 → ℕ) j ≤ cap
      bound_vector
  · exact datapath_template_le mem hConst (by omega) hWord

private theorem chronological_templates_le {r k w cap : ℕ}
    (dispatch : Fetch.Backend) (L : Layout) (low : ℕ) (mem : ℕ → ℕ)
    (hGeometry : ∀ i, (Chronological.initial L 0 mem).regs i ≤ cap)
    (hA : dispatch.argA ≤ cap) (hB : dispatch.argB ≤ cap)
    (hConst : 23 ≤ cap) (hR : r + 2 ≤ cap) (hRows : 2 ^ low ≤ cap)
    (hRow : (r + 2) * k + (w + 1) ≤ cap) (hKK : 2 * k ≤ cap)
    (hWide : 3 * w + 5 ≤ cap) (hWord : 2 ^ w ≤ cap) (hBus : 2 ^ k ≤ cap) :
    ∀ i, (Chronological.Bucket.initialWith dispatch L low r k w mem
      ⟨fun _ => 0, mem⟩ ⟨fun _ => 0, mem⟩ ⟨fun _ => 0, mem⟩).regs i ≤ cap := by
  have hc : 2 ≤ cap := by omega
  have hk : k ≤ cap := by omega
  have hOne : 1 ≤ cap := by omega
  let G := Geometry.selectInputWith dispatch L 0 r k w mem
  have hG : ∀ i, G.regs i ≤ cap := by
    dsimp only [G, Geometry.selectInputWith, Geometry.initialWith]
    apply pair_le (r := 18) (s := 177) _ (prepare_template_le dispatch _ hA hB
      hConst (by omega) hKK (by omega) hWord)
    apply pair_le (r := 13) (s := 5) hGeometry
    dsimp only [Geometry.arguments]
    bound_vector
  have hColumn :
      ∀ i, (ColumnReplay.stepInitialWith dispatch L 0 k w (.status : Column r) mem).regs i ≤
        cap := by
    change ∀ i, (ColumnReplay.initial k w (.status : Column r) G).regs i ≤ cap
    rw [ColumnReplay.initial, ColumnReplay.geometry, ColumnReplay.colTemplate,
      ColumnReplay.cmpTemplate]
    refine pair_le (r := 227) (s := 40) (pair_le (r := 197) (s := 30)
      (pair_le (r := 195) (s := 2) hG ?_) ?_) ?_
    · dsimp only [RowAdjacency.Column.index]
      bound_vector
    · rw [ColumnInput.FromRow.initial]
      refine pair_le (r := 18) (s := 12) (operand_le r k k r _ (by omega) hc (by omega) hk hBus) ?_
      rw [ColumnInput.initial]
      apply set_le (Nat.zero_le _)
      dsimp only [ColumnInput.FromRow.registerIndex]
      bound_vector
    · rw [Normalize.initial]
      apply pair_le (r := 10) (s := 30)
      · change ∀ i, Fin.snoc (α := fun _ => ℕ) (fun _ : Fin 9 => 0) (2 ^ k) i ≤ cap
        exact snoc_le hBus (fun _ => Nat.zero_le _)
      · rw [Successor.FromRow.initial]
        apply pair_le (r := 8) (s := 22) (scan_le 0 k _ (by omega) hc)
        dsimp only [Successor.initial]
        refine join_le (r := 10) (s := 12) (fun _ => Nat.zero_le _) ?_
        bound_vector
  have hEvent : ∀ i, (EventReplay.Caller.stepInitialWith dispatch L 0 r k w mem).regs i ≤ cap := by
    change ∀ i, (EventReplay.Caller.geometryInitial r k w G).regs i ≤ cap
    rw [EventReplay.Caller.geometryInitial, EventReplay.Caller.layout]
    apply pair_le (r := 196) (s := 42) (pair_le (r := 195) (s := 1) hG (fun _ => hRow))
    rw [EventReplay.Caller.template, EventReplay.initial]
    apply pair_le (r := 26) (s := 16)
    · rw [Chronological.Probe.Verify.initial]
      apply pair_le (r := 12) (s := 14)
      · dsimp only [Chronological.Probe.initial]
        bound_vector
      · dsimp only [Chronological.Probe.Check.geometry, EventOutput.probeWidth]
        bound_vector
    · rw [Command.initial, Nat.zero_add]
      apply pair_le (r := 8) (s := 8) (scan_le (EventOutput.probeWidth w) 3 _ (by
        dsimp only [EventOutput.probeWidth]
        omega) hc)
      bound_vector
  rw [Chronological.Bucket.initialWith]
  apply pair_le (r := 1092) (s := 480)
  · rw [AllColumns.initialWith, AllColumns.seedWith]
    apply sweep_le (r := 544) (r + 2) _ hR hOne
    apply pair_le (r := 6) (s := 538)
    · bound_vector
    · rw [OffsetSweep.columnInitialWith]
      exact sweep_le (2 ^ low) _ hRows hOne hColumn
  · rw [OffsetSweep.eventInitialWith]
    exact sweep_le (2 ^ low) _ hRows hOne hEvent

private theorem sorted_memory_template_le {h low r k w cap : ℕ}
    (L : Layout) (mem : ℕ → ℕ) (hGeometry : ∀ i, (Chronological.initial L 0 mem).regs i ≤ cap)
    (hOffset : 2 ^ low ≤ cap) (hSkip : SortedMemoryGeometry.skip h low r k w ≤ cap)
    (hWide : 3 * w + 5 ≤ cap) :
    ∀ i, (SortedMemoryBucket.initial L h low r k w mem ⟨fun _ => 0, mem⟩).regs i ≤ cap := by
  rw [SortedMemoryBucket.initial]
  apply sweep_le (r := 89) (2 ^ low) _ hOffset (by omega)
  rw [SortedMemoryBucket.stepInitial, SortedMemoryLocate.initial, SortedMemoryRead.initial]
  apply pair_le (r := 31) (s := 58)
  · apply pair_le (r := 13) (s := 18) hGeometry
    dsimp only [SortedMemoryLocate.work]
    simp only [SortedMemoryLocate.span, Matrix.cons_val]
    bound_vector
  · apply pair_le (r := 48) (s := 10)
    · rw [SortedMemoryRead.scanInput]
      have hc : 2 ≤ cap := by omega
      exact pair_le (r := 8) (s := 40) (scan_le 0 1 mem (by omega) hc)
        (pair_le (r := 8) (s := 32) (scan_le (0 + 1) (w + 1) mem (by omega) hc)
          (pair_le (r := 8) (s := 24) (scan_le (0 + 1 + (w + 1)) w mem (by omega) hc)
            (pair_le (r := 8) (s := 16) (scan_le (0 + 1 + (w + 1) + w) w mem (by omega) hc)
              (pair_le (r := 8) (s := 8) (scan_le (0 + 1) (w + 1) mem (by omega) hc)
                (scan_le (0 + 1 + (w + 1)) w mem (by omega) hc)))))
    · dsimp only [SortedMemoryCheck.initial, Bool.toNat]
      bound_vector

private theorem chronological_geometry_le {cap : ℕ} (L : Layout) (mem : ℕ → ℕ)
    (hOrigin : L.origin ≤ cap) (hStride : L.stride ≤ cap) (hTerminal : L.terminal ≤ cap)
    (hEdge : L.edge ≤ cap) (hFixed : L.start ≤ cap) (hFirst : L.first ≤ cap)
    (hLast : L.stop ≤ cap) :
    ∀ i, (Chronological.initial L 0 mem).regs i ≤ cap := by
  dsimp only [Chronological.initial]
  bound_vector

private theorem chronological_physical_bounds {h : ℕ} (v : Position h)
    (low r k w fixedAt pre ticks : ℕ) :
    let L := Chronological.physical v low r k w inputBase fixedAt pre ticks
    let D := inputPortSize h low r k w
    L.origin ≤ 2 ^ (h + low) ∧ L.stride ≤ D ∧ L.terminal ≤ inputBase + D ∧
      L.edge ≤ max fixedAt (inputBase + 4 * D) := by
  intro L D
  let W := tickWidth r k w + memoryWidth h low w
  let C := SlotDirection.cells h low
  let S := 2 ^ low
  let P := RelayScan.physical v.1 low W inputBase
  have hTime : S * v.2.val ≤ 2 ^ (h + low) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ h) (2 ^ low)]
    exact Nat.mul_le_mul_left S v.2.isLt.le
  have hW : W ≤ D := by
    apply Nat.le_mul_of_pos_left
    change 0 < C + h
    have := v.1.isLt; omega
  have hTerm : ((h + low) * (h + low) * S) * W ≤ D := by
    apply Nat.mul_le_mul_right W
    exact (Nat.mul_le_mul_right S (Nat.le_add_right _ 1)).trans (Nat.le_add_right C h)
  refine ⟨hTime, hW, ?_, ?_⟩
  · change P.outBase false + ((h + low) * (h + low) * S) * W ≤ _
    change inputBase + 0 * D + ((h + low) * (h + low) * S) * W ≤ _
    calc
      _ = inputBase + ((h + low) * (h + low) * S) * W := by rw [Nat.zero_mul, Nat.add_zero]
      _ ≤ _ := Nat.add_le_add_left hTerm _
  · change (if hl : 0 < v.2.val then
      let j := Neighbors.carry v.2 hl
      P.incBase (decide (((finRotate _).symm v.1).val ≤ j.val)) + (C + j.val) * W
      else fixedAt) ≤ _
    split
    · rename_i hl
      let j := Neighbors.carry v.2 hl
      let b := decide (((finRotate _).symm v.1).val ≤ j.val)
      change (inputBase + (2 + b.toNat) * D) + (C + j.val) * W ≤ _
      have hj : (C + j.val) * W ≤ D :=
        Nat.mul_le_mul_right W (Nat.add_le_add_left j.isLt.le C)
      have hb : (2 + b.toNat) * D ≤ 3 * D :=
        Nat.mul_le_mul_right D (by have := Bool.toNat_le b; omega)
      exact (show inputBase + (2 + b.toNat) * D + (C + j.val) * W ≤ _ by omega).trans
        (le_max_right ..)
    · exact le_max_left ..

private theorem header_cap_bounds (B D d time r programLength bus arithmetic : ℕ) :
    let cap := B + 8 * D + 2 * d + time + r + 2 + 4 * programLength + bus + arithmetic
    B + 6 * D + 2 * d + time ≤ cap ∧ r + 2 ≤ cap ∧ programLength ≤ cap ∧
      bus ≤ cap ∧ arithmetic ≤ cap := by
  dsimp only
  omega

/-- A numeric bound on every word of the weighted verifier's initial register bank.
The zero scratch choices are explicit. The opcode tape starts after the clipped words. -/
theorem serialized_registers_le {h low t r k w : ℕ} (v : Position h) (programLength : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (mem : ℕ → ℕ)
    (cover : advice.length + t ≤ 2 ^ (h + low)) :
    let D := inputPortSize h low r k w
    let fixedAt := inputFixed h low r k w
    let tape := inputClip h low r k w
    let slice := Clock.bucketAdvice h low t advice v.2
    let dispatch := Fetch.ProgramTape.backend
      (instructionArea h low r k w slice.length programLength)
    let header := initialWith dispatch v low t r k inputBase fixedAt tape advice mem
      ⟨fun _ => 0, mem⟩ ⟨fun _ => 0, mem⟩ ⟨fun _ => 0, mem⟩ ⟨fun _ => 0, mem⟩
    ∀ i, header.regs i ≤ inputBase + 8 * D + 2 * (h + low) + 2 ^ (h + low) +
      r + 2 + 4 * programLength + 2 ^ k + Chronological.Arithmetic.budget w := by
  intro D fixedAt tape slice dispatch header
  let d := h + low
  let W := tickWidth r k w + memoryWidth h low w
  let S := 2 ^ low
  let pre := (Clock.literals h low t advice).length
  let L := Chronological.physical v low r k w inputBase fixedAt pre t
  let M := SortedMemoryGeometry.layout v low r k w inputBase
  let cap := inputBase + 8 * D + 2 * d + 2 ^ d + r + 2 + 4 * programLength +
    2 ^ k + Chronological.Arithmetic.budget w
  have hFixed : fixedAt = inputBase + 4 * D := rfl
  have hWpos : 1 ≤ W := by dsimp only [W, Clock.tickWidth]; omega
  have hS : S ≤ SlotDirection.cells h low := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hRows : S * W ≤ D := Nat.mul_le_mul_right _ (hS.trans (Nat.le_add_right _ _))
  have hWidth : W ≤ D := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos low)).trans hRows
  have hS' : S ≤ D := (Nat.le_mul_of_pos_right _ hWpos).trans hRows
  have hK : 2 * k ≤ (r + 2) * k := Nat.mul_le_mul_right _ (by omega)
  have hRow : (r + 2) * k + (w + 1) ≤ W := by dsimp only [W, Clock.tickWidth]; omega
  have hw : w ≤ W := by omega
  have hSlice : slice.length ≤ S := by
    change (Clock.bucketAdvice h low t advice v.2).length ≤ _
    rw [Clock.bucketAdvice_length]
    exact LiteralSlices.count_le ..
  have hClip : slice.length * w ≤ D := (Nat.mul_le_mul hSlice hw).trans hRows
  have hA : dispatch.argA = tape + slice.length * w := rfl
  have hB : dispatch.argB = programLength := rfl
  have hTape : tape = fixedAt + ((r + 2) * k + (w + 1)) := rfl
  have hBudget : 3 * w + 32 ≤ Chronological.Arithmetic.budget w := by
    have hPow : w ≤ 2 ^ w := Nat.lt_two_pow_self.le
    dsimp only [Chronological.Arithmetic.budget]
    omega
  have hWord : 2 ^ w ≤ Chronological.Arithmetic.budget w := by
    dsimp only [Chronological.Arithmetic.budget]
    omega
  have hStop : pre + t = 2 ^ d := Clock.length_literals advice cover
  obtain ⟨hPhysical, hRegCount, hProgCount, hBus, hALU⟩ :=
    header_cap_bounds inputBase D d (2 ^ d) r programLength (2 ^ k)
      (Chronological.Arithmetic.budget w)
  have hPhysical' : inputBase + 6 * D ≤ cap :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hPhysical)
  have maxTime : 2 ^ (h + low) ≤ cap := (Nat.le_add_left _ _).trans hPhysical
  have maxPort : inputPortSize h low r k w ≤ cap :=
    (Nat.le_mul_of_pos_left D (by decide : 0 < 6)).trans
      ((Nat.le_add_left _ _).trans hPhysical')
  have maxFixed : inputBase + 4 * inputPortSize h low r k w ≤ cap :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right D (by decide : 4 ≤ 6)) _).trans hPhysical'
  have maxTerminal : inputBase + inputPortSize h low r k w ≤ cap :=
    (Nat.add_le_add_left (Nat.le_mul_of_pos_left D (by decide : 0 < 4)) _).trans maxFixed
  have hAddress : dispatch.argA ≤ cap := calc
    _ = inputBase + 4 * D + ((r + 2) * k + (w + 1)) + slice.length * w := by
      rw [hA, hTape, hFixed]
    _ ≤ inputBase + 4 * D + D + D :=
      Nat.add_le_add (Nat.add_le_add_left (hRow.trans hWidth) _) hClip
    _ = inputBase + 6 * D := by ring
    _ ≤ cap := hPhysical'
  have hWCap : W ≤ cap := hWidth.trans maxPort
  have hConst : 23 ≤ cap := (by omega : 23 ≤ 3 * w + 32).trans (hBudget.trans hALU)
  have hWW : 3 * w + 5 ≤ cap := (by omega : 3 * w + 5 ≤ 3 * w + 32).trans (hBudget.trans hALU)
  have hPrefix : inputBase + 5 * D + 2 * d + 2 ^ d ≤ cap :=
    (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right D (by decide : 5 ≤ 6)) _) _) _).trans hPhysical
  have hGeom : ∀ j, (Chronological.initial L 0 mem).regs j ≤ cap := by
    obtain ⟨hOrig, hStride, hTerminal, hEdge⟩ :=
      chronological_physical_bounds v low r k w fixedAt pre t
    exact chronological_geometry_le L mem (hOrig.trans maxTime) (hStride.trans maxPort)
      (hTerminal.trans maxTerminal) (hEdge.trans (max_le (hFixed.trans_le maxFixed) maxFixed))
      (hFixed.trans_le maxFixed) ((Nat.le_add_right pre t).trans (hStop.trans_le maxTime))
      (hStop.trans_le maxTime)
  have hMemGeom : ∀ j, (Chronological.initial M 0 mem).regs j ≤ cap := by
    obtain ⟨hOrig, hStride, hTerminal, hEdge⟩ :=
      chronological_physical_bounds v low r k w 0 0 0
    exact chronological_geometry_le M mem (hOrig.trans maxTime) (hStride.trans maxPort)
      (hTerminal.trans maxTerminal) (hEdge.trans (max_le (Nat.zero_le _) maxFixed))
      (hTerminal.trans maxTerminal) (Nat.zero_le _) maxTime
  change ∀ i, header.regs i ≤ cap
  simp only [header, initialWith]
  apply pair_le (r := 1735) (s := 201)
  · simp only [BucketReplay.initialWith]
    apply pair_le (r := 163) (s := 1572)
    · intro j
      exact (prefix_registers_le v advice mem cover j).trans hPrefix
    · change ∀ j, (Chronological.Bucket.initialWith dispatch L low r k w mem
          ⟨fun _ => 0, mem⟩ ⟨fun _ => 0, mem⟩ ⟨fun _ => 0, mem⟩).regs j ≤ cap
      exact chronological_templates_le dispatch L low mem hGeom hAddress (hB.trans_le hProgCount)
        hConst hRegCount (hS'.trans maxPort) (hRow.trans hWCap)
        (hK.trans ((Nat.le_add_right _ _).trans (hRow.trans hWCap)))
        hWW (hWord.trans hALU) hBus
  · apply pair_le (r := 182) (s := 19)
    · have hSkip : SortedMemoryGeometry.skip h low r k w ≤ W := by
        dsimp only [SortedMemoryGeometry.skip, W, Clock.memoryWidth]
        omega
      exact sorted_memory_template_le M mem hMemGeom (hS'.trans maxPort) (hSkip.trans hWCap) hWW
    · let E := BucketEvents.physical v.1 v.2 low r k w inputBase
      have hEW : E.width = W := rfl
      have hSrc : E.source ≤ inputBase + D := by
        change inputBase + (decide (low = 0)).toNat * D ≤ _
        simpa only [Nat.one_mul] using Nat.add_le_add_left
          (Nat.mul_le_mul_right D (Bool.toNat_le (decide (low = 0)))) inputBase
      have hAddr :
          BucketTerminal.address v low r k w inputBase fixedAt t ≤ inputBase + 4 * D := by
        rw [BucketTerminal.address]
        split
        · exact hFixed.le
        · change E.source + (BucketTerminal.last h low).2.val * E.width ≤ _
          have hOffset : (BucketTerminal.last h low).2.val ≤ S :=
            (BucketTerminal.last h low).2.isLt.le
          have hP := (Nat.mul_le_mul_right W hOffset).trans hRows
          rw [hEW]
          omega
      have hLast := Bool.toNat_le (decide (v.2 = (BucketTerminal.last h low).1))
      rw [BucketTerminal.initial, BucketTerminal.headerInput]
      apply pair_le (r := 16) (s := 3)
      · rw [Header.initial]
        apply pair_le (r := 8) (s := 8)
        all_goals exact scan_le _ k mem (by omega) (by omega)
      · dsimp only [BucketTerminal.controlInput]
        bound_vector

/-- The whole physical header fits in the same private word as the exact arithmetic.
The additional inputs are the border buffer and the static appended program lengths. -/
theorem serialized_registers_fit {h low t r k w : ℕ} (v : Position h) (programLength : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (mem : ℕ → ℕ)
    (cover : advice.length + t ≤ 2 ^ (h + low))
    (hGeom : Fits w (8 * inputPortSize h low r k w + 2 * (h + low)))
    (hd : h + low ≤ w + 1) (hk : k ≤ w + 5)
    (hBase : inputBase ≤ 2 ^ w) (hRegs : r + 2 ≤ 2 ^ w) (hProgram : 4 * programLength ≤ 2 ^ w) :
    let slice := Clock.bucketAdvice h low t advice v.2
    let tape := inputClip h low r k w
    let dispatch := Fetch.ProgramTape.backend
      (instructionArea h low r k w slice.length programLength)
    let header := initialWith dispatch v low t r k inputBase (inputFixed h low r k w) tape advice
      mem ⟨fun _ => 0, mem⟩ ⟨fun _ => 0, mem⟩ ⟨fun _ => 0, mem⟩ ⟨fun _ => 0, mem⟩
    ∀ i, Fits (2 * w + 16) (header.regs i) := by
  intro slice tape dispatch header i
  let q := 2 ^ w
  have hq : 1 ≤ q := Nat.two_pow_pos _
  have hq2 : q ≤ q * q := Nat.le_mul_of_pos_left _ hq
  have hq2' : 1 ≤ q * q := hq.trans hq2
  have hw : w ≤ q := Nat.lt_two_pow_self.le
  have hG := hGeom.le
  have hTime : 2 ^ (h + low) ≤ 2 * q := by
    simpa only [q, pow_succ'] using Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have hBus : 2 ^ k ≤ 32 * q := calc
    _ ≤ 2 ^ (w + 5) := Nat.pow_le_pow_right (by decide) hk
    _ = _ := by rw [Nat.pow_add]; dsimp only [q]; ring
  have hArith : Chronological.Arithmetic.budget w ≤ 36 * (q * q) := by
    change q * q + 2 * q + w + 32 ≤ _
    omega
  calc
    header.regs i ≤ inputBase + 8 * inputPortSize h low r k w + 2 * (h + low) +
        2 ^ (h + low) + r + 2 + 4 * programLength + 2 ^ k + Chronological.Arithmetic.budget w :=
      serialized_registers_le v programLength advice mem cover i
    _ ≤ 80 * (q * q) := by dsimp only [q] at *; omega
    _ < 2 ^ 16 * (q * q) := Nat.mul_lt_mul_of_pos_right (by decide) hq2'
    _ = 2 ^ (2 * w + 16) := by
      rw [show 2 * w + 16 = w + w + 16 by omega, Nat.pow_add, Nat.pow_add]
      dsimp only [q]
      ring

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
