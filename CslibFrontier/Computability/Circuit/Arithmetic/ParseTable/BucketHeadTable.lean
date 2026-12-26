/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLinkedRecordPath
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalBucketScalars
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketProgram
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketVerifier
import CslibFrontier.Foundations.GroupTheory.Perm.Fin

/-!
# The head of a cursor-zero bucket from thirteen scalars

The bucket verifier (`BucketVerifier.code`) of the physical clock starts at a cursor-zero bucket
`v` from the register image `BucketVerifier.initial`. With zero scratch banks, the linked program
and the physical input layout, this image is the header of the bucket job, the literal head of
the bucket lead `Recipe.bucketLead`. Each of its `BucketVerifier.registers` words is a fixed
`BucketExpr` in a bank of thirteen binary scalars: the public dimensions `h, low, k, w`, the clock
length `t`, the advice length, the lane of `v`, its carry index (`laneCarry`), and the powers
`2 ^ low, 2 ^ w, 2 ^ k, 2 ^ (h + low), 2 ^ h`.

The table `Recipe.bucketHeadExpr` follows the banks of `BucketVerifier.initial`: the launch prefix,
the comparator loop, the two chronological sweeps (which share the 193 geometry words), the
sorted-memory sweep and the terminal check. The only lane-dependent addresses are the incoming
carry edge and the clipped advice count. The step budget `PhysicalBucket.ticks` of the bucket is
one more expression, `Recipe.bucketTicksExpr`.

## Main definitions

* `Recipe.bucketBase`: the thirteen scalars.
* `Recipe.bucketHeadExpr`: the expression of each head word.
* `Recipe.bucketTicksExpr`: the expression of the step budget.

## Main results

* `Recipe.bucketHeadExpr_eval`: at cursor zero, each head expression evaluates to the register of
  the initial image of the bucket verifier.
* `Recipe.bucketTicksExpr_eval`: the step budget expression evaluates to `PhysicalBucket.ticks`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Checking the private counts” (p. 62)]
  [OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Layers
open Butterfly.PhysicalBucket (inputBase inputPortSize inputFixed inputClip instructionArea)
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program)

/-- The thirteen scalars of a cursor-zero bucket head, in order: `h, low, k, w, t`, the advice
length, the lane, its carry index, `2 ^ low, 2 ^ w, 2 ^ k, 2 ^ (h + low)` and `2 ^ h`. -/
@[expose] def bucketBase (h low k w t adviceLength lane : ℕ) : Fin 13 → ℕ :=
  ![h, low, k, w, t, adviceLength, lane, laneCarry h lane, 2 ^ low, 2 ^ w, 2 ^ k,
    2 ^ (h + low), 2 ^ h]

/-- The width `(115 + 2) * k + (w + 1)` of a register row, over the scalars `bucketBase`. -/
@[expose] def bucketRowWidthExpr : BucketExpr 13 := BucketExpr.rowWidth (.var 2) (.var 3)

/-- The port size `inputPortSize h low 115 k w`, over the scalars `bucketBase`. -/
@[expose] def bucketPortSizeExpr : BucketExpr 13 :=
  BucketExpr.portSize (.var 0) (.var 1) (.var 2) (.var 3) (.var 8)

namespace BucketHead

/-- Expressions over the bank `bucketBase`. -/
private abbrev E := BucketExpr 13

/-- The values of a table of expressions on the bank `b`. -/
private def evalT {m : ℕ} (b : Fin 13 → ℕ) (f : Fin m → E) : Fin m → ℕ := fun j => (f j).eval b

private theorem evalT_append {m n : ℕ} (b : Fin 13 → ℕ) (f : Fin m → E) (g : Fin n → E) :
    evalT b (Fin.append f g) = Fin.append (evalT b f) (evalT b g) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [evalT]

/-- The height `h`. -/
private def vH : E := .var 0
/-- The bucket exponent `low`. -/
private def vLow : E := .var 1
/-- The register count `k`. -/
private def vK : E := .var 2
/-- The word width `w`. -/
private def vW : E := .var 3
/-- The clock length `t`. -/
private def vT : E := .var 4
/-- The advice length. -/
private def vA : E := .var 5
/-- The lane. -/
private def vLane : E := .var 6
/-- The carry index of the lane. -/
private def vCarry : E := .var 7
/-- `2 ^ low`. -/
private def vRows : E := .var 8
/-- `2 ^ w`. -/
private def vRadix : E := .var 9
/-- `2 ^ k`. -/
private def vKPow : E := .var 10
/-- `2 ^ (h + low)`. -/
private def vSpan : E := .var 11
/-- `2 ^ h`. -/
private def vLanes : E := .var 12

/-- `EventOutput.probeWidth w`. -/
private def probeE : E := BucketExpr.probeWidth vW
/-- `Clock.tickWidth 115 k w`. -/
private def tickE : E := BucketExpr.tickWidth vK vW
/-- The memory key width `w + 1 + (h + low)`. -/
private def keyE : E := vW + 1 + (vH + vLow)
/-- `Clock.memoryWidth h low w`. -/
private def memoryE : E := BucketExpr.memoryWidth vH vLow vW
/-- The row stride `tickWidth + memoryWidth`. -/
private def strideE : E := tickE + memoryE
/-- `SlotDirection.cells h low`. -/
private def cellsE : E := BucketExpr.cells vH vLow vRows
/-- `inputBase`. -/
private def baseE : E := .lit inputBase
/-- `inputFixed h low 115 k w`. -/
private def fixedE : E := baseE + 4 * bucketPortSizeExpr
/-- `inputClip h low 115 k w`. -/
private def clipE : E := fixedE + bucketRowWidthExpr
/-- The outgoing buffer `b` of the port image. -/
private def outE (b : E) : E := baseE + b * bucketPortSizeExpr
/-- The incoming buffer `b` of the port image. -/
private def incE (b : E) : E := baseE + (2 + b) * bucketPortSizeExpr
/-- The first row of the lane, `ℓ * 2 ^ low`. -/
private def timeE : E := vLane * vRows
/-- The blank rows before the advice, `2 ^ (h + low) - (A + t)`. -/
private def padE : E := vSpan - (vA + vT)
/-- The literal prefix length `pad + A`. -/
private def preE : E := padE + vA
/-- `LiteralSlices.cut pad A row`. -/
private def cutE (row : E) : E := .min vA (row - padE)
/-- `LiteralSlices.count pad A ℓ2^low 2^low`, the length of the advice slice of the lane. -/
private def countE : E := cutE (timeE + vRows) - cutE timeE
/-- The occupied outgoing source of the lane-zero layer. -/
private def sourceE : E := baseE + .eqBit vLow 0 * bucketPortSizeExpr
/-- The terminal word of the physical layout. -/
private def terminalE : E := outE 0 + ((vH + vLow) * (vH + vLow) * vRows) * strideE
/-- The incoming carry edge of a lane, or `fixed` at lane zero. -/
private def edgeE (fixed : E) : E :=
  .ifZero vLane fixed
    (incE (.leBit (vH - 1) vCarry) + (cellsE + vCarry) * strideE)
/-- The program records start after the clipped advice of the lane. -/
private def programE : E := clipE + countE * vW
/-- The terminal header address. -/
private def atWordE : E := .ifZero vT fixedE (sourceE + (vRows - 1) * strideE)

/-- The inactive literal rows of the lane. -/
private def litRowsE : E := .min vRows (preE - timeE)
/-- The final-lane flag. -/
private def flagE : E := .eqBit vLane (vLanes - 1)

/-- The eight words of `PackedFieldScan.initial base length`. -/
private def scanE (base length : E) : Fin 8 → E := ![base + length, length, 0, 1, 2, 0, 0, 1]

/-- The four control words of an offset sweep over `count` offsets. -/
private def sweepE (count : E) : Fin 4 → E := ![0, count, 1, 1]

/-- A zero bank. -/
private def zeroE (m : ℕ) : Fin m → E := fun _ => 0

/-! ### The launch prefix -/

/-- `RelayScan.initial` of the physical port image. -/
private def relayE : Fin 25 → E := BucketExpr.physicalRelay vH vLow vK vW 0 vRows baseE

/-- `RepeatedWordCheck.initial` of the carry copies. -/
private def repeatE : Fin 9 → E :=
  ![0, vH * strideE, strideE, outE 1 + cellsE * strideE, outE 0 + (cellsE - 1) * strideE,
    1, 1, 0, 0]

/-- `BucketEvents.initial` of the lane-zero source rows. -/
private def eventsE : Fin 19 → E :=
  ![0, vRows * memoryE, memoryE, strideE, sourceE, timeE, tickE, bucketRowWidthExpr, vW + 1,
    keyE, keyE + (vW + 1 + vW + 1), 1, 1, 0, 0, 0, 0, 0, 0]

/-- `BucketLiterals.Scan.initial` of the literal rectangle. -/
private def literalE : Fin 22 → E :=
  Fin.append
    (![0, 0, fixedE, bucketRowWidthExpr, padE, bucketRowWidthExpr + 1 + (vW + 1),
      bucketRowWidthExpr + 1 + (vW + 1) + vW, padE + cutE timeE, vW, clipE, 1, 0, 0] : Fin 13 → E)
    ![0, litRowsE * tickE, tickE, strideE, sourceE, timeE, 1, 1, 0]

/-- `BucketLaunch.initial`. -/
private def launchE : Fin 75 → E :=
  Fin.append (Fin.append relayE repeatE) (Fin.append eventsE literalE)

/-! ### The comparator loop -/

/-- `ComparatorPlan.initial` at index zero. -/
private def planE : Fin 39 → E :=
  ![0, (vH + vLow) * (vH + vLow) * vRows, vRows, vH + vLow, vLow, timeE, strideE, tickE,
    memoryE, vW + 1 + (vH + vLow), 1, 0, outE 0, outE 1, incE 0, incE 1, 0 + vLow,
    (vH - 1) + vLow, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `ComparatorLoop.initial`. -/
private def comparatorE : Fin 70 → E := Fin.append planE (zeroE 31)

/-! ### The chronological sweeps -/

/-- `Chronological.initial L 0` of a layout with the given edge, start, first and stop words. -/
private def selectorE (edge start first stop : E) : Fin 13 → E :=
  ![0, vRows * vLane, strideE, terminalE, edge, start, first, stop, 0, 0, 0, 0, 0]

/-- `Operand.Fetched.initial` of the program records at the zero predecessor. -/
private def fetchedE : Fin 33 → E :=
  Fin.append (Fin.append (scanE (0 + vK) vK)
      (![0, programE, .lit (program.map RegisterTrace.Jobs.Instruction.native).length,
        0, 0, 0, 0] : Fin 7 → E))
    (![0, 0, 115, vK, vRadix, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 18 → E)

/-- `Datapath.Install.template`. -/
private def installE : Fin 51 → E :=
  Fin.append
    (Fin.append
      (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] :
        Fin 23 → E) (![0, 0, 2] : Fin 3 → E))
    (Fin.append
      (![0, 0, 0, 0, vW, vRadix, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 0, 0, 0] :
        Fin 24 → E) (![0] : Fin 1 → E))

/-- `Prepare.initial` at the zero predecessor and slot. -/
private def prepareE : Fin 175 → E :=
  Fin.append
    (Fin.append (Fin.append (scanE 0 vK) (scanE (0 + vK) vK))
      (Fin.append fetchedE (Fin.append fetchedE
        (Fin.append fetchedE (Fin.append (scanE 0 (vW + 1)) (![vRadix] : Fin 1 → E))))))
    installE

/-- `Geometry.initial` of the chronological layout at offset zero. -/
private def geometryE : Fin 193 → E :=
  Fin.append (Fin.append (selectorE (edgeE fixedE) fixedE preE (preE + vT))
    (![vK, bucketRowWidthExpr, 0, 0, 0] : Fin 5 → E)) prepareE

/-- `Successor.FromRow.initial` with zero inputs and `Normalize.initial`'s modulus. -/
private def normalizeE : Fin 31 → E :=
  Fin.append (Fin.append (scanE 0 vK)
    (Fin.append (zeroE 10) (![115, 0, 1, 2, 3, 4, 5, 6, 7, 13, 0, 0] : Fin 12 → E)))
    (![vKPow] : Fin 1 → E)

/-- `ColumnInput.FromRow.initial` of the status column. -/
private def fromRowE : Fin 30 → E :=
  Fin.append
    (![0, 115, 115, vK, vKPow, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 18 → E)
    (![0, 0, 0, 0, 115, 115, 0, vRadix, 0, 0, 0, 0] : Fin 12 → E)

/-- `ColumnReplay.template` of the status column. -/
private def columnE : Fin (193 + 2 + 30 + 31) → E :=
  Fin.append (Fin.append (Fin.append geometryE (![0, (0 + 1) * vK] : Fin 2 → E)) fromRowE)
    normalizeE

/-- `EventReplay.initial` with zero inputs. -/
private def eventTailE : Fin 41 → E :=
  Fin.append
    (Fin.append (![0, 0, 0, 0, 0, vRadix, 0, 6, 8, 0, 0, 0] : Fin 12 → E)
      (![0, probeE, vW + 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1] : Fin 13 → E))
    (Fin.append (scanE (0 + probeE) 3) (![0, 0, 0, 8, 9, 13, 0, 0] : Fin 8 → E))

/-- The successor sweep: `OffsetSweep.initial` of `AllColumns.initial`. -/
private def successorE : Fin (4 + 528 + 528) → E :=
  Fin.append
    (Fin.append (sweepE vRows)
      (Fin.append
        (Fin.append (sweepE (115 + 2)) (Fin.append (![0, vK, 115, 1, 2, 0] : Fin 6 → E) columnE))
        (zeroE 262)))
    (zeroE 528)

/-- The event sweep: `OffsetSweep.initial` of `EventReplay.Caller.liveInput`. -/
private def eventSweepE : Fin (4 + 235 + 235) → E :=
  Fin.append
    (Fin.append (sweepE vRows)
      (Fin.append (Fin.append geometryE (![bucketRowWidthExpr] : Fin 1 → E)) eventTailE))
    (zeroE 235)

/-! ### The sorted-memory sweep and the terminal check -/

/-- `SortedMemoryRead.initial` at the zero row. -/
private def readE : Fin 58 → E :=
  let a := vW + 1
  Fin.append
    (Fin.append (scanE 0 1) <| Fin.append (scanE (0 + 1) a) <|
      Fin.append (scanE (0 + 1 + a) vW) <| Fin.append (scanE (0 + 1 + a + vW) vW) <|
        Fin.append (scanE (0 + 1) a) (scanE (0 + 1 + a) vW))
    (![0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : Fin 10 → E)

/-- The sorted-memory sweep at offset zero. -/
private def sortedE : Fin 162 → E :=
  let skip := tickE + (vW + 1 + (vH + vLow))
  Fin.append
    (Fin.append (sweepE vRows)
      (Fin.append
        (Fin.append (selectorE (edgeE 0) terminalE 0 vSpan)
          (![skip + 1, skip + 1 + (vW + 1), vW + 1, vW, 0, 0, 0, 0] : Fin 8 → E))
        readE))
    (zeroE 79)

/-- `BucketTerminal.initial`. -/
private def terminalCheckE : Fin 18 → E :=
  Fin.append (Fin.append (scanE atWordE vK) (scanE (atWordE + vK) vK))
    (![flagE, 1] : Fin 2 → E)

end BucketHead

open BucketHead

/-- The expression of each word of the head of a cursor-zero bucket, over the thirteen scalars
`bucketBase`. -/
def bucketHeadExpr : Fin BucketVerifier.registers → BucketExpr 13 :=
  Fin.append (Fin.append (Fin.append launchE comparatorE) (Fin.append successorE eventSweepE))
    (Fin.append sortedE terminalCheckE)

/-- The expression of the step budget `PhysicalBucket.ticks` of a bucket, over the thirteen
scalars `bucketBase`. -/
def bucketTicksExpr : BucketExpr 13 :=
  let width := tickE + memoryE
  let rows : BucketExpr 13 := .min vRows (vSpan - vT - vLane * vRows)
  let column := 88 * vK + 11 * (vW + 1) + 185 + ((115 + 2) * (8 + (22 * vK + 78) + 262 + 6) + 2)
  let event := 88 * vK + 11 * (vW + 1) + 185 + (16 * probeE + 75)
  let chron := (vRows * (28 + (column + 2) + 528 + 6) + 2) +
    (vRows * (28 + (event + 2) + 235 + 6) + 2) + 1
  let cost := 55 * bucketPortSizeExpr + 11 * (vH * width) +
    23 * (vRows * ((vW + 1 + (vH + vLow)) + ((vW + 1 + (vW + vW)) + 1))) +
    30 * (rows * tickE) +
    (vH + vLow) * (vH + vLow) * vRows * (14 * (vW + 1 + (vH + vLow)) + 11 * width + 124) +
    14 + chron + 1
  2 * .lit BucketVerifier.registers + 5 +
    (cost + (vRows * (22 * (vW + 1) + 33 * vW + 157) + 22 * vK + 12) + 1) + 1

/-- **The step budget** `PhysicalBucket.ticks` of a bucket at lane `l` is its expression on the
thirteen scalars, for every advice length. -/
theorem bucketTicksExpr_eval {h : ℕ} (l : Lane h) (low t k w adviceLength : ℕ) :
    bucketTicksExpr.eval (bucketBase h low k w t adviceLength l.val) =
      PhysicalBucket.ticks l low t 115 k w := by
  rfl

section Head

variable {h w : ℕ} (t k low : ℕ) (v : Position h) (zero : v.1.val = 0)
  (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))

local notation "B" => bucketBase h low k w t (List.length advice) (Fin.val (Prod.snd v))

/-- The literal prefix is the padding followed by the advice. -/
private theorem literals_length :
    (Clock.literals h low t advice).length = preE.eval B := by
  simp only [Clock.literals, Probe.paddedAdviceRows, List.length_append, List.length_replicate,
    List.length_map]
  rfl

include zero in
/-- The carry edge of the chronological layout. -/
private theorem physical_edge (fixed : E) (pre ticks : ℕ) :
    (Chronological.physical v low 115 k w inputBase (fixed.eval B) pre ticks).edge =
      (edgeE fixed).eval B := by
  by_cases positive : 0 < v.2.val
  · have carry := laneCarry_eq v.2
    rw [dite_eq_left positive] at carry
    simp only [Chronological.physical, dite_eq_left positive, RelayScan.physical,
      val_finRotate_symm, zero, ↓reduceIte]
    change _ = if v.2.val = 0 then _ else _
    rw [ite_eq_right (Nat.ne_of_gt positive)]
    change _ = inputBase + (2 + (decide (h - 1 ≤ laneCarry h v.2.val)).toNat) *
      inputPortSize h low 115 k w + (SlotDirection.cells h low + laneCarry h v.2.val) *
      (Clock.tickWidth 115 k w + Clock.memoryWidth h low w)
    rw [carry]
  · have lane : v.2.val = 0 := by omega
    simp only [Chronological.physical, dite_eq_right positive]
    change _ = if v.2.val = 0 then _ else _
    rw [ite_eq_left lane]

/-- The final row of the clock lies in the last lane, at the last offset. -/
private theorem finalCoordinates (h low : ℕ) :
    (Batcher.coordinates h low (Clock.finalPos h low)).1.val = 2 ^ h - 1 ∧
    (Batcher.coordinates h low (Clock.finalPos h low)).2.val = 2 ^ low - 1 := by
  let lane : Lane h := ⟨2 ^ h - 1, Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩
  let off : Offset low := ⟨2 ^ low - 1, Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩
  have row : Batcher.row lane off = Clock.finalPos h low := by
    apply Fin.ext
    change 2 ^ low - 1 + 2 ^ low * (2 ^ h - 1) = 2 ^ (h + low) - 1
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, pow_add, Nat.mul_comm (2 ^ h) (2 ^ low)]
    have bound := Nat.le_mul_of_pos_right (2 ^ low) (Nat.two_pow_pos h)
    have positive := Nat.two_pow_pos low
    omega
  rw [← row, Batcher.coordinates_row]
  exact ⟨rfl, rfl⟩

include zero in
/-- The terminal header address is `atWordE`: the fixed row without ticks, else the last source
row of the lane-zero layer. -/
private theorem atWord_eval :
    (if t = 0 then inputFixed h low 115 k w else
      BucketCompare.wordBase (Clock.physicalSchedule h low 115 k w) v.1
        (RelayScan.physical v.1 low (Clock.tickWidth 115 k w + Clock.memoryWidth h low w)
          inputBase).outBase 0 (Batcher.coordinates h low (Clock.finalPos h low)).2) =
      atWordE.eval B := by
  rw [← BucketEvents.row_eq_wordBase v zero, (finalCoordinates h low).2]
  rfl

/-- The final-lane flag of the terminal check. -/
private theorem final_flag :
    decide (v.2 = (Batcher.coordinates h low (Clock.finalPos h low)).1) =
      decide (v.2.val = 2 ^ h - 1) := by
  simp only [Fin.ext_iff, (finalCoordinates h low).1]

private theorem banks_regs {r s : ℕ} (x : Data r) (regs : Fin s → ℕ) :
    (x.banks regs).regs = Fin.append x.regs regs := rfl

local notation "P" => program.map RegisterTrace.Jobs.Instruction.native

include zero in
/-- The initial image of the bucket verifier at a cursor-zero bucket is the gather of
`bucketHeadExpr`, as a function. -/
private theorem initial_regs_eq :
    (BucketVerifier.initial (instructionArea h low 115 k w
        (Clock.bucketAdvice h low t advice v.2).length (P).length) v low t 115 k inputBase
      (inputFixed h low 115 k w) (inputClip h low 115 k w) advice (fun _ => 0)
      ⟨fun _ => 0, fun _ => 0⟩ ⟨fun _ => 0, fun _ => 0⟩ ⟨fun _ => 0, fun _ => 0⟩
      ⟨fun _ => 0, fun _ => 0⟩).regs = evalT B bucketHeadExpr := by
  have pre := literals_length t k low v advice
  have clipped : _ = countE.eval B := Clock.bucketAdvice_length h low t advice v.2
  have chronEdge := physical_edge t k low v zero advice fixedE
  have sortedEdge := physical_edge t k low v zero advice 0
  have word := atWord_eval t k low v zero advice
  unfold BucketVerifier.initial
  simp only [banks_regs, pre, clipped, word, final_flag, BucketLaunch.initial,
    BucketCopies.launchInput, BucketLiterals.Scan.initial, ComparatorLoop.initial,
    Chronological.OffsetSweep.initial, Chronological.Geometry.successorInput,
    Chronological.AllColumns.initial_eq,
    Chronological.ColumnReplay.template, Chronological.ColumnReplay.initial,
    Chronological.ColumnInput.FromRow.initial, Chronological.Normalize.initial,
    Chronological.Successor.FromRow.initial, Chronological.EventReplay.Caller.liveInput,
    Chronological.EventReplay.Caller.template, Chronological.EventReplay.initial,
    Chronological.Command.initial, Chronological.Geometry.initial, Chronological.Prepare.initial,
    Chronological.Header.initial, Chronological.Operand.Fetched.initial,
    Chronological.Fetch.FromRow.initial, Chronological.Operand.Slot.initial,
    Chronological.Datapath.Install.template, Chronological.Datapath.initial,
    Chronological.Action.Clocked.initial, Chronological.Arithmetic.Clocked.initial,
    SortedMemoryBucket.initial_eq, SortedMemoryLocate.initial,
    SortedMemoryRead.initial, SortedMemoryRead.scanInput, BucketTerminal.initial,
    bucketHeadExpr, launchE, comparatorE, successorE, eventSweepE, columnE, geometryE,
    prepareE, fetchedE, installE, normalizeE, fromRowE, eventTailE, readE, sortedE,
    terminalCheckE, literalE, evalT_append]
  repeat' apply congrArg₂ Fin.append
  all_goals first
    | rfl
    | funext i
      fin_cases i <;> first
        | rfl
        | exact chronEdge (preE.eval B) t
        | exact sortedEdge 0 0
        | simp [evalT, relayE, BucketExpr.physicalRelay, planE, RelayScan.initial,
            RelayScan.physical, ComparatorPlan.initial, -finRotate_symm_apply,
            val_finRotate_symm, zero, BucketExpr.eval, bucketBase, vH, vLow]

include zero in
/-- **The head of a cursor-zero bucket is the gather** of `bucketHeadExpr` on its thirteen
scalars: with zero memory, zero scratch banks, the linked program and the physical input layout,
each register of the initial image of the bucket verifier is its head expression on
`bucketBase`. -/
theorem bucketHeadExpr_eval (j : Fin BucketVerifier.registers) :
    (bucketHeadExpr j).eval B =
      (BucketVerifier.initial (instructionArea h low 115 k w
          (Clock.bucketAdvice h low t advice v.2).length (P).length) v low t 115 k inputBase
        (inputFixed h low 115 k w) (inputClip h low 115 k w) advice (fun _ => 0)
        ⟨fun _ => 0, fun _ => 0⟩ ⟨fun _ => 0, fun _ => 0⟩ ⟨fun _ => 0, fun _ => 0⟩
        ⟨fun _ => 0, fun _ => 0⟩).regs j :=
  (congrFun (initial_regs_eq t k low v zero advice) j).symm

end Head

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
