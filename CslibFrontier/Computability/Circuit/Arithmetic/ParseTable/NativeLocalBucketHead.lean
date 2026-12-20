/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalBucketScalars
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBucketEventStartup
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBucketLaunchStartup
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBucketSortedMemoryStartup
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBucketStartupScratch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePiPrimitives
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBucketLaunchStartup
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBucketEventStartup
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBucketSortedMemoryStartup
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBucketTerminalStartup
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBucketStartupScratch
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedBucketBody
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketProgramInput
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketInput
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketDescriptor
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyNativeWeightedBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketEvents
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLiterals
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyLiteralSlices
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyNetwork
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronological
import all CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryGeometry
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock
import all CslibFrontier.Computability.WordRAM.Trace.ButterflySlotDirection
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorLoop
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyClock
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyMemory
import all CslibFrontier.Computability.WordRAM.Trace.EventOutput

/-!
# The head of a cursor-zero bucket from thirteen scalars

The 1936-word register image `retainedBucketHead` of the original cursor-zero bucket at lane `ℓ`
is a gather from a bank of thirteen binary scalars: the public dimensions `h, low, k, w`, the
clock length `t`, the advice length, the lane `ℓ`, its carry index (`laneCarry`), and the powers
`2 ^ low, 2 ^ w, 2 ^ k, 2 ^ (h + low), 2 ^ h`. Every word is a fixed `BucketExpr` in this bank:

* words `0 … 176` are the launch keys (`bucketLaunchScalars_head`);
* words `177 … 443` are the chronological column template (`bucketColumnTemplateScalars_head`),
  whose only lane-dependent address is the incoming carry edge;
* words `1255 … 1496` are the event template: four control words, a copy of the column
  geometry and a fixed tail;
* words `1735 … 1827` are the sorted-memory row, gathered from its 24-word seed bank;
* words `1917 … 1935` are the terminal row;
* the remaining 1138 words are zero scratch (`retainedBucketHead_scratch`).

The serialized clock `3878 + serializedTicks` of the bucket is one more expression.

## Main definitions

* `Recipe.bucketBase`: the thirteen scalars.
* `Recipe.bucketHeadExpr`: the expression of each head word.
* `Recipe.bucketHeadList`, `Recipe.bucketTicksExpr`: the head as a list, and the clock.

## Main results

* `Recipe.ofFn_retainedBucketHead`: the listed head of a cursor-zero bucket is the gather.
* `Recipe.bucketTicksExpr_eval`: the serialized clock is the clock expression.
* `Recipe.bucketHeadList_polyTime`: the gather is polynomial-time on any computed bank.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Layers Butterfly.NativeWeightedBucket
open BinaryLane.NativeRetainedOldFactors
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program)

/-- The thirteen scalars of a cursor-zero bucket head, in order: `h, low, k, w, t`, the advice
length, the lane, its carry index, `2 ^ low, 2 ^ w, 2 ^ k, 2 ^ (h + low)` and `2 ^ h`. -/
def bucketBase (h low k w t adviceLength lane : ℕ) : Fin 13 → ℕ :=
  ![h, low, k, w, t, adviceLength, lane, laneCarry h lane, 2 ^ low, 2 ^ w, 2 ^ k,
    2 ^ (h + low), 2 ^ h]

namespace BucketHead

/-- Expressions over the bank `bucketBase`. -/
abbrev E := BucketExpr 13

/-- The height `h`. -/
def vH : E := .var 0
/-- The bucket exponent `low`. -/
def vLow : E := .var 1
/-- The register count `k`. -/
def vK : E := .var 2
/-- The word width `w`. -/
def vW : E := .var 3
/-- The clock length `t`. -/
def vT : E := .var 4
/-- The advice length. -/
def vA : E := .var 5
/-- The lane. -/
def vLane : E := .var 6
/-- The carry index of the lane. -/
def vCarry : E := .var 7
/-- `2 ^ low`. -/
def vRows : E := .var 8
/-- `2 ^ w`. -/
def vRadix : E := .var 9
/-- `2 ^ k`. -/
def vKPow : E := .var 10
/-- `2 ^ (h + low)`. -/
def vSpan : E := .var 11
/-- `2 ^ h`. -/
def vLanes : E := .var 12

/-- `Clock.tickWidth 115 k w`. -/
def tickE : E := ((115 + 2) * vK + (vW + 1)) + ((((vW + 1) + vW) + 1) + 3)
/-- `Clock.memoryWidth h low w`. -/
def memoryE : E := (vW + 1 + (vH + vLow)) + ((vW + 1 + (vW + vW)) + 1)
/-- `SlotDirection.cells h low`. -/
def cellsE : E := ((vH + vLow) * (vH + vLow) + 1) * vRows
/-- The row stride `tickWidth + memoryWidth`. -/
def strideE : E := tickE + memoryE
/-- `inputPortSize h low 115 k w`. -/
def portE : E := (cellsE + vH) * strideE
/-- `inputBase`. -/
def baseE : E := 1936 + 1
/-- `inputFixed h low 115 k w`. -/
def fixedE : E := baseE + 4 * portE
/-- `inputClip h low 115 k w`. -/
def clipE : E := fixedE + ((115 + 2) * vK + (vW + 1))
/-- `bucketTerminalSource h low k w`. -/
def terminalSourceE : E := baseE + .eqBit vLow 0 * ((cellsE + vH) * strideE)
/-- `EventOutput.probeWidth w`. -/
def probeE : E := ((vW + 1) + vW) + 1
/-- `LiteralSlices.cut pad length row`. -/
def cutE (pad length row : E) : E := .min length (row - pad)
/-- `LiteralSlices.count pad length base size`. -/
def countE (pad length base size : E) : E :=
  cutE pad length (base + size) - cutE pad length base
/-- The incoming carry address of a positive lane, `SortedMemoryStartup.Bank.edgeAddress`. -/
def edgeBodyE : E := baseE + (2 + .leBit (vH - 1) vCarry) * portE + (cellsE + vCarry) * strideE
/-- The chronological edge: the fixed row at lane zero, else the incoming carry address. -/
def chronoEdgeE : E := .ifZero vLane fixedE edgeBodyE
/-- The sorted-memory edge: zero at lane zero, else the incoming carry address. -/
def sortedEdgeE : E := .ifZero vLane 0 edgeBodyE

/-- The 41 launch keys, `bucketLaunchScalars`. -/
def launchE : Fin 41 → E :=
  let depth := vH + vLow
  let previous := vH - 1
  let rows := vRows
  let ordinary := (depth * depth + 1) * rows
  let chrono := tickE
  let memory := memoryE
  let stride := chrono + memory
  let span := (ordinary + vH) * stride
  let addrBits := vW + 1
  let key := addrBits + depth
  let suffix := key + (addrBits + (vW + vW) + 1)
  let raw := 117 * vK + (vW + 1)
  let time := vLane * rows
  let pad := vSpan - (vA + vT)
  let first := cutE pad vA time
  let inactive : E := .min rows (pad + vA - time)
  ![0, 1, 2, stride, rows, depth, ordinary, 0, vLow, previous, span,
    baseE, baseE + span, baseE + 2 * span, baseE + 3 * span,
    vH * stride, (baseE + span) + ordinary * stride, baseE + (ordinary - 1) * stride,
    rows * suffix, suffix, terminalSourceE, time, chrono, raw, addrBits, key,
    key + (addrBits + vW + 1), fixedE, pad, raw + 1 + addrBits,
    pad + first, vW, clipE, inactive * chrono, depth * depth * rows,
    memory, previous + vLow, vK, 115, 117, raw + 1 + addrBits + vW]

/-- The 41 chronological keys, `bucketGeometryScalars`, with the edge `edge`. -/
def geomE (edge : E) : Fin 41 → E :=
  let depth := vH + vLow
  let rows := vRows
  let stride := tickE + memoryE
  let pad := vSpan - (vA + vT)
  let pre := pad + vA
  let clip := countE pad vA (vLane * rows) rows
  Fin.append (fun i : Fin 24 => BucketExpr.lit i.val)
    (![rows * vLane, stride, baseE + (depth * depth * rows) * stride, edge, fixedE, pre,
      pre + vT, vK, 117 * vK + (vW + 1), vK + vK, clipE + clip * vW,
      .lit (program.map RegisterTrace.Jobs.Instruction.native).length, 115,
      vRadix, vW + 1, vW, vKPow] : Fin 17 → E)

/-- The 24 seed words of the sorted-memory row, `SortedMemoryStartup.Bank.formed`. -/
def formedE : Fin 24 → E :=
  let addr := vW + 1
  let last := 1 + addr + vW + vW
  ![vLane, vH, vRows, tickE + memoryE, baseE, vSpan, tickE + (vW + 1 + (vH + vLow)), vW, 0, 1, 2,
    vCarry, vRows * vLane, baseE + ((vH + vLow) * (vH + vLow) * vRows) * (tickE + memoryE), 0,
    cellsE, addr, 1 + addr, 1 + addr + vW, last, 0, (vH + vLow) * (vH + vLow) * vRows, vH - 1, 0]

/-- The seed word of each of the 93 words of the sorted-memory row; column `14` is the edge. -/
def sortedColumns : Fin 93 → Fin 24 :=
  Fin.append (![8, 2, 9, 9] : Fin 4 → Fin 24)
    (Fin.append
      (Fin.append (![8, 12, 3, 13, 14, 13, 8, 5, 8, 8, 8, 8, 8] : Fin 13 → Fin 24)
        (![6, 9, 17, 18, 19, 17, 18, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] :
          Fin 18 → Fin 24))
      (Fin.append
        (Fin.append (![9, 9, 8, 9, 10, 8, 8, 9] : Fin 8 → Fin 24)
          (Fin.append (![17, 16, 8, 9, 10, 8, 8, 9] : Fin 8 → Fin 24)
          (Fin.append (![18, 7, 8, 9, 10, 8, 8, 9] : Fin 8 → Fin 24)
          (Fin.append (![19, 7, 8, 9, 10, 8, 8, 9] : Fin 8 → Fin 24)
            (Fin.append (![17, 16, 8, 9, 10, 8, 8, 9] : Fin 8 → Fin 24)
              (![18, 7, 8, 9, 10, 8, 8, 9] : Fin 8 → Fin 24))))))
        (![8, 8, 8, 8, 8, 8, 8, 8, 9, 8] : Fin 10 → Fin 24)))

/-- The 93 words of the sorted-memory row: the edge at the edge column, else a seed word. -/
def sortedE (j : Fin 93) : E :=
  if (sortedColumns j).val = 14 then sortedEdgeE else formedE (sortedColumns j)

/-- The 19 terminal words, `bucketTerminalWords`. -/
def terminalE : Fin 19 → E :=
  let atWord := BucketExpr.ifZero vT fixedE (terminalSourceE + (vRows - 1) * (tickE + memoryE))
  let flag : E := .eqBit vLane (vLanes - 1)
  fun j => Fin.addCases
    (fun i : Fin 16 => Fin.addCases (![atWord + vK, vK, 0, 1, 2, 0, 0, 1] : Fin 8 → E)
      ![atWord + vK + vK, vK, 0, 1, 2, 0, 0, 1] i) (![flag, 1, 0] : Fin 3 → E) j

/-- The four event control words. -/
def controlE : Fin 4 → E := ![0, vRows, 1, 1]

/-- The 43 fixed tail words of the event template. -/
def tailE : Fin 43 → E :=
  Fin.append (![117 * vK + (vW + 1)] : Fin 1 → E)
    (Fin.append (Fin.append (![0, 0, 0, 0, 0, vRadix, 0, 6, 8, 0, 0, 0] : Fin 12 → E)
      (![0, probeE, vW + 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0] : Fin 14 → E))
      (Fin.append (![probeE + 3, 3, 0, 1, 2, 0, 0, 1] : Fin 8 → E)
        (![0, 0, 0, 8, 9, 13, 0, 0] : Fin 8 → E)))

end BucketHead

open BucketHead

/-- The expression of each word of the cursor-zero bucket head. -/
def bucketHeadExpr (j : Fin 1936) : BucketExpr 13 :=
  if h₁ : j.val < 177 then launchE (bucketLaunchSources ⟨j.val, h₁⟩)
  else if h₂ : j.val < 444 then
    geomE chronoEdgeE (bucketColumnTemplateSources ⟨j.val - 177, by omega⟩)
  else if j.val < 1255 then 0
  else if h₃ : j.val < 1259 then controlE ⟨j.val - 1255, by omega⟩
  else if h₄ : j.val < 1454 then
    geomE chronoEdgeE (bucketGeometrySources ⟨j.val - 1259, by omega⟩)
  else if h₅ : j.val < 1497 then tailE ⟨j.val - 1454, by omega⟩
  else if j.val < 1735 then 0
  else if h₆ : j.val < 1828 then sortedE ⟨j.val - 1735, by omega⟩
  else if j.val < 1917 then 0
  else terminalE ⟨j.val - 1917, by omega⟩

/-- The head of a cursor-zero bucket on the bank `b`, as a list of 1936 words. -/
def bucketHeadList (b : Fin 13 → ℕ) : List ℕ :=
  List.ofFn fun j => (bucketHeadExpr j).eval b

/-- The serialized clock `3878 + serializedTicks` of a cursor-zero bucket. -/
def bucketTicksExpr : BucketExpr 13 :=
  let pre := vSpan - (vA + vT) + vA
  let width := tickE + memoryE
  let eSuffix : BucketExpr 13 := (vW + 1 + (vH + vLow)) + ((vW + 1 + (vW + vW)) + 1)
  let gRows : BucketExpr 13 := .min vRows (pre - vLane * vRows)
  let launchCost := 55 * portE + 11 * (vH * width) + 23 * (vRows * eSuffix) +
    31 * (gRows * tickE) +
    (vH + vLow) * (vH + vLow) * vRows * (14 * (vW + 1 + (vH + vLow)) + 11 * width + 126) + 16
  let columnCost := 110 * vK + 3 * 13 + 11 * (vW + 1) + 533
  let eventCost := 88 * vK + 3 * 13 + 11 * (vW + 1) + 16 * probeE + 503
  let replayCost := launchCost + (((115 + 2) * (vRows * columnCost + 560) + 2) +
    (vRows * eventCost + 2) + 1) + 1
  let memoryCost := vRows * (22 * (vW + 1) + 33 * vW + 170) + 2
  3878 + (replayCost + (memoryCost + (22 * vK + 10) + 1) + 1)

section Banks

variable (h low k w t A ℓ : ℕ)

local notation "B" => bucketBase h low k w t A ℓ

theorem eval_launchE (m : Fin 41) :
    (launchE m).eval B = bucketLaunchScalars h low t k w A ℓ m := by
  unfold launchE bucketLaunchScalars
  fin_cases m <;> rfl

theorem eval_geomE (edge : BucketExpr 13) (m : Fin 41) :
    (geomE edge m).eval B = bucketGeometryScalars h low t k w A ℓ (edge.eval B)
      (program.map RegisterTrace.Jobs.Instruction.native).length m := by
  fin_cases m <;> rfl

theorem eval_terminalE (j : Fin 19) :
    (terminalE j).eval B = bucketTerminalWords
      (bucketTerminalAddress t (inputFixed h low 115 k w) (bucketTerminalSource h low k w)
        (2 ^ low) (Clock.tickWidth 115 k w + Clock.memoryWidth h low w)) k
      (decide (ℓ = 2 ^ h - 1)).toNat j := by
  fin_cases j <;> rfl

private theorem eval_controlE (i : Fin 4) :
    (controlE i).eval B = BucketEventStartup.eventControl low i := by
  fin_cases i <;> rfl

private theorem eval_tailE (i : Fin 43) :
    (tailE i).eval B = BucketEventStartup.eventTail k w i := by
  fin_cases i <;> rfl

private theorem sortedColumns_eq : sortedColumns = SortedMemoryStartup.Bank.columns := by
  funext j
  fin_cases j <;> rfl

private theorem eval_formedE (c target : ℕ) (mem : ℕ → ℕ) (hc : laneCarry h ℓ = c)
    (i : Fin 24) :
    (formedE i).eval B =
      (SortedMemoryStartup.Bank.formed h low k w ℓ c target mem).regs (Fin.castAdd 2 i) := by
  subst hc
  fin_cases i <;> rfl

/-- **The serialized clock** of any cursor-zero bucket is the clock expression. -/
theorem bucketTicksExpr_eval (v : Position h) (hℓ : v.2.val = ℓ) :
    bucketTicksExpr.eval B = 3878 + serializedTicks v low t 115 k w A := by
  subst hℓ
  rfl

end Banks

section Head

variable {h w : ℕ} (t k low : ℕ) (v : Position h) (zero : v.1.val = 0)
  (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))

local notation "B" => bucketBase h low k w t (List.length advice) (Fin.val (Prod.snd v))

include zero in
/-- At a positive lane, the sorted-memory edge is the incoming carry address. -/
private theorem sortedEdge_eval :
    (SortedMemoryGeometry.layout v low 115 k w inputBase).edge = sortedEdgeE.eval B := by
  rw [SortedMemoryStartup.Bank.physicalEdge v zero]
  change _ = if v.2.val = 0 then 0 else edgeBodyE.eval B
  unfold SortedMemoryStartup.Bank.edgeAddress
  split
  · rfl
  · change _ = 1936 + 1 + (2 + (decide (h - 1 ≤ laneCarry h v.2.val)).toNat) *
      inputPortSize h low 115 k w + (SlotDirection.cells h low + laneCarry h v.2.val) *
      (Clock.tickWidth 115 k w + Clock.memoryWidth h low w)
    rw [laneCarry_eq]

include zero in
/-- The chronological edge is the fixed row at lane zero and the carry address elsewhere. -/
private theorem chronoEdge_eval (pre ticks : ℕ) :
    (Chronological.physical v low 115 k w inputBase (inputFixed h low 115 k w) pre ticks).edge =
      chronoEdgeE.eval B := by
  change _ = if v.2.val = 0 then fixedE.eval B else edgeBodyE.eval B
  split
  · rename_i hl
    simp only [Chronological.physical, hl, Nat.lt_irrefl, dite_false]
    rfl
  · rename_i hl
    have sorted := SortedMemoryStartup.sortedEdge_eq_chronological (k := k) (w := w) v
      (inputFixed h low 115 k w) pre ticks (low := low)
    rw [ite_eq_right hl] at sorted
    rw [← sorted, sortedEdge_eval t k low v zero advice]
    change (if v.2.val = 0 then 0 else edgeBodyE.eval B) = _
    rw [ite_eq_right hl]

include zero in
private theorem sortedWord_eval (i : Fin 93) :
    retainedBucketHead t k v advice low (Fin.natAdd 1735 (Fin.castAdd 19 (i.castAdd 89))) =
      (sortedE i).eval B := by
  rw [show _ = _ from SortedMemoryStartup.retainedSortedWord t k low v advice (fun _ => 0) i]
  unfold sortedE
  split
  · rename_i he
    have hcol : (SortedMemoryStartup.Bank.columns i).castAdd 2 = SortedMemoryStartup.Bank.edge :=
      Fin.ext (by rw [← sortedColumns_eq]; exact he)
    obtain rfl := SortedMemoryStartup.Bank.edgeColumn i hcol
    rw [SortedMemoryStartup.Bank.actualEdgeColumn, sortedEdge_eval t k low v zero advice]
  · rename_i hne
    have away : (SortedMemoryStartup.Bank.columns i).castAdd 2 ≠ SortedMemoryStartup.Bank.edge :=
      fun he => hne (by rw [sortedColumns_eq]; exact congrArg Fin.val he)
    rw [← SortedMemoryStartup.Bank.apply_column (low := low) (k := k) (w := w) v 0 (fun _ => 0) i
      away, sortedColumns_eq]
    exact (eval_formedE h low k w t advice.length v.2.val _ 0 (fun _ => 0) (laneCarry_eq v.2)
      _).symm

include zero in
/-- **Each word of the cursor-zero bucket head is its expression** on the thirteen scalars. -/
theorem retainedBucketHead_eq_eval (j : Fin 1936) :
    retainedBucketHead t k v advice low j = (bucketHeadExpr j).eval B := by
  have edge := chronoEdge_eval t k low v zero advice (Clock.literals h low t advice).length t
  have hj := j.isLt
  unfold bucketHeadExpr
  by_cases h₁ : j.val < 177
  · rw [dite_eq_left h₁, eval_launchE,
      bucketLaunchScalars_head v zero low t k advice ⟨j.val, h₁⟩]
    exact congrArg _ (Fin.ext rfl)
  rw [dite_eq_right h₁]
  by_cases h₂ : j.val < 444
  · rw [dite_eq_left h₂, eval_geomE, ← edge, bucketColumnTemplateScalars_head v low t k advice]
    exact congrArg _ (Fin.ext (by simp only [Fin.val_natAdd, Fin.val_castAdd]; omega))
  rw [dite_eq_right h₂]
  by_cases h₀ : j.val < 1255
  · rw [ite_eq_left h₀]
    exact retainedBucketHead_scratch t k low v advice j (.inl ⟨by omega, h₀⟩)
  rw [ite_eq_right h₀]
  by_cases h₃ : j.val < 1259
  · rw [dite_eq_left h₃, eval_controlE]
    have read := BucketEventStartup.control_read t k low v advice ⟨j.val - 1255, by omega⟩
    rw [← read]
    exact congrArg _ (Fin.ext (by
      simp only [BucketEventStartup.eventIndex, Fin.val_castAdd]; omega))
  rw [dite_eq_right h₃]
  by_cases h₄ : j.val < 1454
  · rw [dite_eq_left h₄, eval_geomE, ← edge, bucketGeometryScalars_head v low t k advice]
    let i : Fin 195 := ⟨j.val - 1259, by omega⟩
    have copy := BucketEventStartup.retainedBucketHead_event_geometry t k low v advice i
    have hcol : BucketEventStartup.columnGeometryIndex i = Fin.natAdd 177 (Fin.castAdd 1564 i) :=
      Fin.ext rfl
    rw [hcol] at copy
    rw [← copy]
    exact congrArg _ (Fin.ext (by
      simp only [BucketEventStartup.eventIndex, Fin.val_natAdd, Fin.val_castAdd, i]; omega))
  rw [dite_eq_right h₄]
  by_cases h₅ : j.val < 1497
  · rw [dite_eq_left h₅, eval_tailE]
    have read := BucketEventStartup.tail_read t k low v advice ⟨j.val - 1454, by omega⟩
    rw [← read]
    exact congrArg _ (Fin.ext (by
      simp only [BucketEventStartup.eventIndex, Fin.val_natAdd]; omega))
  rw [dite_eq_right h₅]
  by_cases h₀' : j.val < 1735
  · rw [ite_eq_left h₀']
    exact retainedBucketHead_scratch t k low v advice j (.inr (.inl ⟨by omega, h₀'⟩))
  rw [ite_eq_right h₀']
  by_cases h₆ : j.val < 1828
  · rw [dite_eq_left h₆, ← sortedWord_eval t k low v zero advice]
    exact congrArg _ (Fin.ext (by simp only [Fin.val_natAdd, Fin.val_castAdd]; omega))
  rw [dite_eq_right h₆]
  by_cases h₀'' : j.val < 1917
  · rw [ite_eq_left h₀'']
    exact retainedBucketHead_scratch t k low v advice j (.inr (.inr ⟨by omega, h₀''⟩))
  rw [ite_eq_right h₀'', eval_terminalE, ← retainedBucketHead_terminal t k low v advice]
  exact congrArg _ (Fin.ext (by simp only [Fin.val_natAdd]; omega))

include zero in
/-- **The listed head of a cursor-zero bucket is the gather** from its thirteen scalars. -/
theorem ofFn_retainedBucketHead :
    List.ofFn (retainedBucketHead t k v advice low) = bucketHeadList B := by
  unfold bucketHeadList
  congr 1
  funext j
  exact retainedBucketHead_eq_eval t k low v zero advice j

end Head

section PolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- The thirteen scalars are polynomial-time in binary, from unary dimensions `h, low, k, w`
and a binary clock length, advice length and lane. -/
theorem bucketBase_polyTime {h low k w t A ℓ : α → ℕ}
    (hh : ComputableInPolyTime h input encUnary) (hlow : ComputableInPolyTime low input encUnary)
    (hk : ComputableInPolyTime k input encUnary) (hw : ComputableInPolyTime w input encUnary)
    (ht : ComputableInPolyTime t input encNat) (hA : ComputableInPolyTime A input encNat)
    (hℓ : ComputableInPolyTime ℓ input encNat) (i : Fin 13) :
    ComputableInPolyTime (fun a => bucketBase (h a) (low a) (k a) (w a) (t a) (A a) (ℓ a) i)
      input encNat := by
  fin_cases i
  · exact unary_to_binary.comp hh
  · exact unary_to_binary.comp hlow
  · exact unary_to_binary.comp hk
  · exact unary_to_binary.comp hw
  · exact ht
  · exact hA
  · exact hℓ
  · exact laneCarry_polyTime hh hℓ
  · exact binary_two_pow.comp hlow
  · exact binary_two_pow.comp hw
  · exact binary_two_pow.comp hk
  · exact binary_two_pow.comp (unary_add' hh hlow)
  · exact binary_two_pow.comp hh

/-- **The head gather is polynomial-time** on any bank whose entries are, as a list of binary
words. -/
theorem bucketHeadList_polyTime {b : α → Fin 13 → ℕ}
    (hb : ∀ i, ComputableInPolyTime (fun a => b a i) input encNat) :
    ComputableInPolyTime (fun a => bucketHeadList (b a)) input (encList encNat) :=
  ComputableInPolyTime.ofFn fun j => BucketExpr.eval_polyTime hb (bucketHeadExpr j)

/-- The serialized clock is polynomial-time on any bank whose entries are, in binary. -/
theorem bucketTicksExpr_polyTime {b : α → Fin 13 → ℕ}
    (hb : ∀ i, ComputableInPolyTime (fun a => b a i) input encNat) :
    ComputableInPolyTime (fun a => bucketTicksExpr.eval (b a)) input encNat :=
  BucketExpr.eval_polyTime hb bucketTicksExpr

end PolyTime

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
