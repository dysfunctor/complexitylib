/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBucketTerminalStartup
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBucketTerminalStartup
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedBucketBody
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyNativeWeightedBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketReplay
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLaunch
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketCopies
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyNetwork
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketEvents
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLiterals
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorLoop
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorPlan
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalAllColumns
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnSweep
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOffsetSweep
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnInput
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalNormalize
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalSuccessor
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnReplay
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalGeometry
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalPrepare
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalHeader
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOperand
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalFetch
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalProgramTape
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalDatapath
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalAction
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalArithmetic
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronological
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketProgramInput
import all CslibFrontier.Computability.WordRAM.PackedFieldScan
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.GroupTheory.Perm.Fin

/-! # Install the original public bucket launch and its first traversal controls -/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors

open WordRAM WordRAM.RegisterTrace.Compiler Butterfly Butterfly.Layers
open Butterfly.Clock Butterfly.NativeWeightedBucket Butterfly.Chronological

private def relaySources : Fin 25 → Fin 41 :=
  ![0, 3, 4, 5, 6, 7, 8, 0, 0, 0, 0, 0, 9, 0, 10, 11, 12, 13, 14, 1, 1, 0, 0, 0, 0]

private def copiesSources : Fin 10 → Fin 41 := ![0, 15, 3, 16, 17, 1, 1, 0, 0, 0]

private def eventsSources : Fin 22 → Fin 41 :=
  ![0, 18, 19, 3, 20, 21, 22, 23, 24, 25, 26, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def literalSources : Fin 25 → Fin 41 :=
  ![0, 0, 27, 23, 28, 29, 40, 30, 31, 32, 1, 0, 0, 0,
    0, 33, 22, 3, 20, 21, 1, 1, 0, 0, 0]

private def comparatorSources : Fin 81 → Fin 41 :=
  Fin.append (![
    0, 34, 4, 5, 8, 21, 3, 22, 35, 25, 1, 0, 11, 12, 13, 14, 8, 36, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      : Fin 48 → Fin 41) (fun _ : Fin 33 => 0)

private def loopSources : Fin 14 → Fin 41 :=
  ![0, 39, 1, 1, 0, 37, 38, 1, 2, 0, 0, 4, 1, 1]

/-- Source register for each of the first 177 words of the bucket head. -/
def bucketLaunchSources : Fin 177 → Fin 41 :=
  Fin.append (Fin.append
    (Fin.append (Fin.append relaySources copiesSources)
      (Fin.append eventsSources literalSources)) comparatorSources) loopSources

/-- Forty-one numeric keys shared by the launch checks and the first chronological
traversal. Only the numbered owner lane and public dimensions are required. -/
def bucketLaunchScalars (h low t k w adviceLength lane : ℕ) : Fin 41 → ℕ :=
  let depth := h + low
  let previous := h - 1
  let rows := 2 ^ low
  let ordinary := (depth * depth + 1) * rows
  let chrono := tickWidth 115 k w
  let memory := memoryWidth h low w
  let stride := chrono + memory
  let span := (ordinary + h) * stride
  let addrBits := w + 1
  let key := addrBits + depth
  let suffix := key + (addrBits + (w + w) + 1)
  let raw := 117 * k + (w + 1)
  let time := lane * rows
  let pad := 2 ^ depth - (adviceLength + t)
  let first := LiteralSlices.cut pad adviceLength time
  let inactive := min rows (pad + adviceLength - time)
  ![0, 1, 2, stride, rows, depth, ordinary, 0, low, previous, span,
    inputBase, inputBase + span, inputBase + 2 * span, inputBase + 3 * span,
    h * stride, (inputBase + span) + ordinary * stride, inputBase + (ordinary - 1) * stride,
    rows * suffix, suffix, bucketTerminalSource h low k w, time, chrono, raw, addrBits, key,
    key + (addrBits + w + 1), inputFixed h low 115 k w, pad, raw + 1 + addrBits,
    pad + first, w, inputClip h low 115 k w, inactive * chrono, depth * depth * rows,
    memory, previous + low, k, 115, 117, raw + 1 + addrBits + w]

private theorem append_comp {m n : ℕ} {α β : Type} (f : α → β)
    (a : Fin m → α) (b : Fin n → α) :
    f ∘ Fin.append a b = Fin.append (f ∘ a) (f ∘ b) := by
  funext i
  refine Fin.addCases (fun x => ?_) (fun x => ?_) i
  · simp only [Function.comp_apply, Fin.append_left]
  · simp only [Function.comp_apply, Fin.append_right]

section Readback

variable {h w : ℕ} (v : Position h) (zero : v.1.val = 0) (low t k : ℕ)
  (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))

local notation "Scalars" =>
  bucketLaunchScalars h low t k w (List.length advice) (Fin.val (Prod.snd v))
local notation "Base" => inputBase
local notation "Chrono" => tickWidth 115 k w
local notation "Stride" => Chrono + memoryWidth h low w
local notation "E" => BucketEvents.physical (Prod.fst v) (Prod.snd v) low 115 k w Base
local notation "P" => RelayScan.physical (Prod.fst v) low Stride Base
local notation "Pre" => List.length (Clock.literals h low t advice)
local notation "G" => BucketLiterals.Scan.physical v low 115 k w Base Pre
local notation "Pad" => 2 ^ (h + low) - (List.length advice + t)
local notation "Fixed" => inputFixed h low 115 k w
local notation "Tape" => inputClip h low 115 k w
local notation "PLen" => 117 * k + (w + 1)
local notation "LiteralLayout" =>
  BucketLiterals.Layout.mk Fixed PLen Pad (PLen + 1 + (w + 1)) w
    (Pad + LiteralSlices.cut Pad (List.length advice) (BucketEvents.Layout.time E)) Tape

private theorem pair_regs {r s : ℕ} (x : Data r) (y : Data s) :
    (BucketLaunch.pair x y).regs = Fin.append x.regs y.regs := rfl

include zero in
private theorem scalarRelay :
    Scalars ∘ relaySources = (RelayScan.initial P (fun _ => 0)).regs := by
  funext i
  fin_cases i <;> simp [relaySources, bucketLaunchScalars, RelayScan.initial, RelayScan.physical,
    -finRotate_symm_apply, val_finRotate_symm, SlotDirection.cells, zero,
    Bool.toNat]

private theorem scalarCopies :
    Scalars ∘ copiesSources = (BucketCopies.initial (h * Stride) Stride
      ((P).outBase true + SlotDirection.cells h low * Stride)
      ((P).outBase false + (SlotDirection.cells h low - 1) * Stride) (fun _ => 0)).regs := by
  funext i
  fin_cases i <;> simp [copiesSources, bucketLaunchScalars, BucketCopies.initial,
    RelayScan.physical, SlotDirection.cells, Bool.toNat]

private theorem scalarEvents :
    Scalars ∘ eventsSources = (BucketEvents.initial E (fun _ => 0)).regs := by
  funext i
  fin_cases i <;> simp [eventsSources, bucketLaunchScalars, BucketEvents.initial,
    BucketEvents.physical, bucketTerminalSource, RelayScan.physical, SlotDirection.cells,
    BucketEvents.Layout.width, BucketEvents.Layout.suffix,
    BucketEvents.Layout.key, BucketEvents.Layout.blank, Memory.fields]

private theorem scalarLiterals :
    Scalars ∘ literalSources =
      (BucketLiterals.Scan.initial G LiteralLayout (fun _ => 0)).regs := by
  funext i
  fin_cases i <;> simp [literalSources, bucketLaunchScalars, BucketLiterals.Scan.initial,
    BucketLiterals.initial, BucketLiterals.Layout.commandStart, BucketLiterals.Scan.physical,
    BucketEvents.physical,
    bucketTerminalSource, RelayScan.physical, SlotDirection.cells, BucketEvents.Layout.width,
    BucketEvents.Layout.suffix, BucketEvents.Layout.key, Memory.fields, Clock.literals,
    Fin.addCases]

include zero in
private theorem scalarComparator :
    Scalars ∘ comparatorSources =
      (ComparatorLoop.initial v low 115 k w Base (fun _ => 0)).regs := by
  unfold comparatorSources ComparatorLoop.initial BucketLaunch.pair
  rw [append_comp]
  congr 1
  · funext i
    fin_cases i <;> simp [bucketLaunchScalars, ComparatorPlan.initial, RelayScan.physical,
      -finRotate_symm_apply, val_finRotate_symm, SlotDirection.cells, zero,
      Bool.toNat]

include zero in
/-- The first 177 original startup cells are projections from the compact numeric bank. -/
theorem bucketLaunchScalars_head (i : Fin 177) :
    Scalars (bucketLaunchSources i) = retainedBucketHead t k v advice low (Fin.castAdd 1759 i) := by
  refine Fin.addCases (m := 163) (n := 14) (fun j => ?_) (fun j => ?_) i
  · have eq : Scalars ∘ Fin.append
        (Fin.append (Fin.append relaySources copiesSources)
          (Fin.append eventsSources literalSources)) comparatorSources = (BucketLaunch.pair
          (BucketLaunch.initial P (h * Stride)
            ((P).outBase true + SlotDirection.cells h low * Stride)
            ((P).outBase false + (SlotDirection.cells h low - 1) * Stride)
            E G LiteralLayout (fun _ => 0))
          (ComparatorLoop.initial v low 115 k w Base (fun _ => 0))).regs := by
      simp only [append_comp, scalarRelay _ zero, scalarCopies, scalarEvents, scalarLiterals,
        scalarComparator _ zero]
      rfl
    change (Scalars ∘ bucketLaunchSources) (Fin.castAdd 14 j) = _
    rw [bucketLaunchSources, append_comp, Fin.append_left]
    refine (congrFun eq j).trans ?_
    have index : Fin.castAdd 1759 (Fin.castAdd 14 j) =
        Fin.castAdd 201 (Fin.castAdd 1572 j) := Fin.ext rfl
    rw [index]
    simp only [retainedBucketHead, NativeWeightedBucket.initialWith, BucketReplay.initialWith,
      BucketLaunch.pair, Fin.addCases_left]
  · have index : Fin.castAdd 1759 (Fin.natAdd 163 j) =
        Fin.castAdd 201 (Fin.natAdd 163
          (Fin.castAdd 480 (Fin.castAdd 544 (Fin.castAdd 534 j)))) := Fin.ext rfl
    rw [index]
    change Scalars (bucketLaunchSources (Fin.natAdd 163 j)) = _
    rw [bucketLaunchSources, Fin.append_right]
    simp only [retainedBucketHead, NativeWeightedBucket.initialWith, BucketReplay.initialWith,
      Bucket.initialWith, BucketLaunch.pair, Fin.addCases_left, Fin.addCases_right]
    fin_cases j <;> rfl

end Readback

private abbrev dstReg : Fin 42 := 0
private abbrev oneReg : Fin 42 := 2

private def storeLaunch {n : ℕ} (sources : Fin n → Fin 41) : Code .exact 42 :=
  storeBank dstReg oneReg (List.ofFn fun i => (sources i).succ)

private theorem storeLaunch_exec {n width : ℕ} (sources : Fin n → Fin 41)
    (scalars : Fin 41 → ℕ) (start : ℕ) (mem : ℕ → ℕ) (unit : scalars 1 = 1)
    (room : Fits width (start + n)) :
    ∃ y, Exec width (storeLaunch sources) ⟨Fin.cons start scalars, mem⟩ y (2 * n + 1) ∧
      (∀ i : Fin n, y.mem (start + i.val) = scalars (sources i)) ∧
      (∀ a, a < start ∨ start + n ≤ a → y.mem a = mem a) := by
  let regs := List.ofFn fun i => (sources i).succ
  let init : Data 42 := ⟨Fin.cons start scalars, mem⟩
  have apart : ∀ r ∈ regs, r ≠ dstReg := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact Fin.succ_ne_zero _
  have endRoom : Fits width (init.regs dstReg + regs.length) := by
    simpa only [init, dstReg, Fin.cons_zero, regs, List.length_ofFn] using room
  obtain ⟨y, exec, eq⟩ := storeBank_exec dstReg oneReg (by decide) regs init unit apart endRoom
  refine ⟨y, ?_, fun i => ?_, fun a outer => ?_⟩
  · simpa only [regs, init, storeLaunch, List.length_ofFn] using exec
  · let j : Fin regs.length := ⟨i.val, by simp [regs]⟩
    rw [eq]
    refine (writeWords_add_fin _ _ _ j).trans ?_
    simp only [regs, List.getElem_ofFn, init, Fin.cons_succ]
    rfl
  · rw [eq, writeWords_of_not_owns]
    simp only [Block.Owns, init, dstReg, Fin.cons_zero, regs, List.length_ofFn]
    omega

/-- Install all launch, comparator and first loop control words in physical order. -/
def bucketLaunchStartupCode : Code .exact 42 :=
  storeLaunch bucketLaunchSources

/-- Load the common public geometry, the original owner ordinal, and the head base. -/
def bucketLaunchStartupInitial (head h low t k w adviceLength lane : ℕ)
    (mem : ℕ → ℕ) : Data 42 :=
  ⟨Fin.cons head (bucketLaunchScalars h low t k w adviceLength lane), mem⟩

/-- The fixed launch writer produces 177 words in exactly 355 ticks. The output satisfies the
actual original bucket head on this interval and leaves all later head fields untouched. -/
theorem bucketLaunchStartup_install {h w width : ℕ} (v : Position h) (zero : v.1.val = 0)
    (t k low : ℕ) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (head : ℕ) (mem : ℕ → ℕ) (room : Fits width (head + 177)) :
    let lane := (positionNumber h h (numberedButterflyPosition h v)).val
    ∃ y, Exec width bucketLaunchStartupCode
        (bucketLaunchStartupInitial head h low t k w advice.length lane mem) y 355 ∧
      (∀ i : Fin 177, y.mem (head + i.val) = retainedBucketHead t k v advice low
        (Fin.castAdd 1759 i)) ∧
      (∀ a, a < head ∨ head + 177 ≤ a → y.mem a = mem a) := by
  intro lane
  obtain ⟨y, exec, writes, frame⟩ := storeLaunch_exec (width := width) bucketLaunchSources
    (bucketLaunchScalars h low t k w advice.length lane) head mem rfl room
  refine ⟨y, exec, fun i => ?_, frame⟩
  rw [writes, show lane = v.2.val from bucketOwner_lane v zero]
  exact bucketLaunchScalars_head v zero low t k advice i

private def rowGeometrySources : Fin 18 → Fin 41 :=
  ![0, 24, 25, 26, 27, 28, 29, 30, 0, 0, 0, 0, 0, 31, 32, 0, 0, 0]

private def headerSources : Fin 16 → Fin 41 :=
  ![31, 31, 0, 1, 2, 0, 0, 1, 33, 31, 0, 1, 2, 0, 0, 1]

private def operandSources : Fin 33 → Fin 41 :=
  ![33, 31, 0, 1, 2, 0, 0, 1, 0, 34, 35, 0, 0, 0, 0,
    0, 0, 36, 31, 37, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def slotSources : Fin 11 → Fin 41 := ![38, 38, 0, 1, 2, 0, 0, 1, 37, 0, 0]

private def actionSources : Fin 26 → Fin 41 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 0, 0, 2]

private def arithmeticSources : Fin 25 → Fin 41 :=
  ![0, 0, 0, 0, 39, 37, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 0, 0, 0, 0]

/-- Read the selected operand layout and the one repeated arithmetic template. -/
def bucketGeometrySources : Fin 195 → Fin 41 :=
  Fin.append rowGeometrySources <|
    Fin.append
      (Fin.append headerSources <|
        Fin.append operandSources <| Fin.append operandSources <|
          Fin.append operandSources slotSources)
      (Fin.append actionSources arithmeticSources)

/-- The chronological selector's numeric keys. The only lane-dependent address not computed
by the elementary expressions here is the preceding carry port's address. -/
def bucketGeometryScalars (h low t k w adviceLength lane edge programLength : ℕ) : Fin 41 → ℕ :=
  let depth := h + low
  let rows := 2 ^ low
  let stride := tickWidth 115 k w + memoryWidth h low w
  let pad := 2 ^ depth - (adviceLength + t)
  let pre := pad + adviceLength
  let clip := LiteralSlices.count pad adviceLength (lane * rows) rows
  Fin.append (fun i : Fin 24 => i.val) <|
    (![rows * lane, stride, inputBase + (depth * depth * rows) * stride, edge,
      inputFixed h low 115 k w, pre, pre + t, k, 117 * k + (w + 1), k + k,
      inputClip h low 115 k w + clip * w, programLength, 115, 2 ^ w, w + 1, w, 2 ^ k]
        : Fin 17 → ℕ)

section GeometryReadback

open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program)
open Chronological.Fetch

variable {h w : ℕ} (v : Position h) (low t k : ℕ)
  (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))

local notation "Program" => Memory.ordinary program
local notation "Pre" => List.length (Clock.literals h low t advice)
local notation "Fixed" => inputFixed h low 115 k w
local notation "L" => Chronological.physical v low 115 k w inputBase Fixed Pre t
local notation "Clipped" => List.length (Clock.bucketAdvice h low t advice (Prod.snd v))
local notation "Fetch" => ProgramTape.backend (instructionArea h low 115 k w Clipped
  (List.length Program))
local notation "Keys" => bucketGeometryScalars h low t k w (List.length advice)
  (Fin.val (Prod.snd v)) (Chronological.Layout.edge L) (List.length Program)

private theorem geometryRows_eq :
    Keys ∘ rowGeometrySources =
      (BucketLaunch.pair (Chronological.initial L 0 (fun _ => 0))
        (Geometry.arguments 115 k w (fun _ => 0))).regs := by
  funext i
  fin_cases i <;> simp [rowGeometrySources, bucketGeometryScalars, Chronological.initial,
    Chronological.physical, Geometry.arguments, RelayScan.physical, Bool.toNat, Clock.literals,
    Fin.append, BucketLaunch.pair, Fin.addCases]

private theorem geometryHeader_eq :
    Keys ∘ headerSources = (Chronological.Header.initial 0 k (fun _ => 0)).regs := by
  funext i
  fin_cases i <;> simp [headerSources, bucketGeometryScalars, Chronological.Header.initial,
    PackedFieldScan.initial, BucketLaunch.pair, Fin.append, Fin.addCases]

private theorem geometryOperand_eq :
    Keys ∘ operandSources = (Operand.Fetched.initialWith Fetch 0 115 k w (fun _ => 0)).regs := by
  funext i
  fin_cases i <;>
    simp [operandSources, bucketGeometryScalars, Operand.Fetched.initialWith,
      Operand.initial, Fetch.FromRow.initialWith, ProgramTape.backend, Backend.initial,
      instructionArea, Clock.bucketAdvice_length, PackedFieldScan.initial, BucketLaunch.pair,
      Data.set, Fin.append, Fin.addCases]

private theorem geometrySlot_eq :
    Keys ∘ slotSources = (Operand.Slot.initial w 0 (fun _ => 0)).regs := by
  funext i
  fin_cases i <;> simp [slotSources, bucketGeometryScalars, Operand.Slot.initial,
    PackedFieldScan.initial, BucketLaunch.pair, Fin.append, Fin.addCases]

private theorem geometryAction_eq :
    Keys ∘ actionSources = (Action.Clocked.initial 0 0 ⟨0, 0, 0, 0⟩ 0 0 false 0
      (fun _ => 0)).regs := by
  funext i
  fin_cases i <;> rfl

private theorem geometryArithmetic_eq :
    Keys ∘ arithmeticSources =
      (Arithmetic.Clocked.initial w 0 0 0 0 0 (fun _ => 0)).regs := by
  funext i
  fin_cases i <;> rfl

-- Reduce the nested geometry, fetch, and arithmetic register images in one comparison.
/-- The column and event checks share these exact first 195 chronological words. -/
theorem bucketGeometryScalars_exact :
    Keys ∘ bucketGeometrySources =
      (Geometry.selectInputWith Fetch L 0 115 k w (fun _ => 0)).regs := by
  change Keys ∘ Fin.append rowGeometrySources
    (Fin.append (Fin.append headerSources (Fin.append operandSources
      (Fin.append operandSources (Fin.append operandSources slotSources))))
      (Fin.append actionSources arithmeticSources)) = _
  simp only [append_comp, geometryRows_eq, geometryHeader_eq, geometryOperand_eq,
    geometrySlot_eq, geometryAction_eq, geometryArithmetic_eq]
  simp only [Geometry.selectInputWith, Geometry.initialWith, Prepare.initialWith,
    Prepare.gatherInputWith, Prepare.gathered, Datapath.Install.template, Datapath.initial,
    pair_regs]
  rfl

/-- The geometry written once for the column traversal occupies offsets 177 through 371. -/
theorem bucketGeometryScalars_head (i : Fin 195) :
    Keys (bucketGeometrySources i) =
      retainedBucketHead t k v advice low (Fin.natAdd 177 (Fin.castAdd 1564 i)) := by
  refine (congrFun (bucketGeometryScalars_exact v low t k advice) i).trans ?_
  have index : Fin.natAdd 177 (Fin.castAdd 1564 i) =
      Fin.castAdd 201 (Fin.natAdd 163 (Fin.castAdd 480 (Fin.castAdd 544
        (Fin.natAdd 4 (Fin.natAdd 6 (Fin.castAdd 267 (Fin.natAdd 4
          (Fin.castAdd 40 (Fin.castAdd 30 (Fin.castAdd 2 i)))))))))) := by
    apply Fin.ext
    change 177 + i.val = 163 + (4 + (6 + (4 + i.val)))
    omega
  rw [index]
  simp only [retainedBucketHead, NativeWeightedBucket.initialWith, BucketReplay.initialWith,
    Bucket.initialWith, AllColumns.initialWith, AllColumns.seedWith, OffsetSweep.columnInitialWith,
    OffsetSweep.initial, ColumnReplay.stepInitialWith, ColumnReplay.initial, ColumnReplay.geometry,
    BucketLaunch.pair, Fin.addCases_left, Fin.addCases_right]

/-- Install the owner-specific chronological geometry and its fetch and arithmetic template. -/
def bucketGeometryStartupCode : Code .exact 42 :=
  storeLaunch bucketGeometrySources

/-- The chronological selector uses a numeric lane and the already computed carry edge. -/
def bucketGeometryStartupInitial (head h low t k w adviceLength lane edge programLength : ℕ)
    (mem : ℕ → ℕ) : Data 42 :=
  ⟨Fin.cons (head + 177)
    (bucketGeometryScalars h low t k w adviceLength lane edge programLength), mem⟩

/-- The shared 195-word geometry is generated in 391 instructions. Its exact readback is
the source region for the event initializer, and writes stay inside the geometry interval. -/
theorem bucketGeometryStartup_install {width : ℕ} (zero : v.1.val = 0)
    (head edge : ℕ) (mem : ℕ → ℕ) (hEdge : edge = (L).edge)
    (room : Fits width (head + 372)) :
    let lane := (positionNumber h h (numberedButterflyPosition h v)).val
    ∃ y, Exec width bucketGeometryStartupCode
        (bucketGeometryStartupInitial head h low t k w advice.length lane edge
          (Program).length mem) y 391 ∧
      (∀ i : Fin 195, y.mem (head + 177 + i.val) =
        retainedBucketHead t k v advice low (Fin.natAdd 177 (Fin.castAdd 1564 i))) ∧
      (∀ a, a < head + 177 ∨ head + 372 ≤ a → y.mem a = mem a) := by
  intro lane
  obtain ⟨y, exec, writes, frame⟩ := storeLaunch_exec (width := width) bucketGeometrySources
    (bucketGeometryScalars h low t k w advice.length lane edge (Program).length)
    (head + 177) mem rfl (by simpa only [Nat.add_assoc] using room)
  refine ⟨y, exec, fun i => ?_, frame⟩
  rw [writes, hEdge, show lane = v.2.val from bucketOwner_lane v zero]
  exact bucketGeometryScalars_head v low t k advice i

open WordRAM.RegisterTrace.Compiler.RowAdjacency

private def columnReaderSources : Fin 30 → Fin 41 :=
  ![0, 36, 36, 31, 40, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 36, 36, 0, 37, 0, 0, 0, 0]

private def columnComparisonSources : Fin 40 → Fin 41 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 40, 31, 31, 0, 1, 2, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 1, 2, 3, 4, 5, 6, 7, 13, 0, 0]

private def columnTailSources : Fin 72 → Fin 41 :=
  Fin.append (Fin.append (![0, 31] : Fin 2 → Fin 41) columnReaderSources)
    columnComparisonSources

/-- The geometry and column-specific template share the same small public scalar bank. -/
def bucketColumnTemplateSources : Fin 267 → Fin 41 :=
  Fin.append bucketGeometrySources columnTailSources

private theorem columnReader_eq :
    Keys ∘ columnReaderSources =
      (ColumnInput.FromRow.initial 115 k w 0 0 0 0 0 115 (fun _ => 0)).regs := by
  funext i
  fin_cases i <;> rfl

-- Each comparison word reduces through its nested successor and word-reader register banks.
private theorem columnComparison_eq :
    Keys ∘ columnComparisonSources =
      (Normalize.initial 115 k 0 (fun _ => 0) (fun _ => 0)).regs := by
  funext i
  fin_cases i <;> first | rfl | exact (Nat.zero_add k).symm

/-- The 267-word template includes the exact 195-word shared geometry and the original
column-specific comparison and reader banks. -/
theorem bucketColumnTemplateScalars_exact :
    Keys ∘ bucketColumnTemplateSources =
      (ColumnReplay.stepInitialWith Fetch L 0 k w (.status : Column 115) (fun _ => 0)).regs := by
  funext i
  refine Fin.addCases (m := 195) (n := 72) (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, bucketColumnTemplateSources, Fin.append_left]
    refine (congrFun (bucketGeometryScalars_exact v low t k advice) j).trans ?_
    have idx : Fin.castAdd 72 j = Fin.castAdd 40 (Fin.castAdd 30 (Fin.castAdd 2 j)) :=
      Fin.ext rfl
    rw [idx]
    simp only [ColumnReplay.stepInitialWith, ColumnReplay.initial, ColumnReplay.geometry,
      BucketLaunch.pair, Fin.addCases_left]
  · refine Fin.addCases (m := 32) (n := 40) (fun x => ?_) (fun x => ?_) j
    · refine Fin.addCases (m := 2) (n := 30) (fun q => ?_) (fun q => ?_) x
      · have idx : Fin.natAdd 195 (Fin.castAdd 40 (Fin.castAdd 30 q)) =
            Fin.castAdd 40 (Fin.castAdd 30 (Fin.natAdd 195 q)) := Fin.ext rfl
        simp only [Function.comp_apply, bucketColumnTemplateSources, columnTailSources,
          Fin.append_right, Fin.append_left]
        rw [idx]
        simp only [ColumnReplay.stepInitialWith, ColumnReplay.initial, ColumnReplay.geometry,
          BucketLaunch.pair, Fin.addCases_left, Fin.addCases_right]
        fin_cases q <;> simp [bucketGeometryScalars, Fin.append, Fin.addCases, Column.index]
      · have idx : Fin.natAdd 195 (Fin.castAdd 40 (Fin.natAdd 2 q)) =
            Fin.castAdd 40 (Fin.natAdd 197 q) := by
          apply Fin.ext
          change 195 + (2 + q.val) = 197 + q.val
          omega
        simp only [Function.comp_apply, bucketColumnTemplateSources, columnTailSources,
          Fin.append_right, Fin.append_left]
        rw [idx]
        simp only [ColumnReplay.stepInitialWith, ColumnReplay.initial, BucketLaunch.pair,
          Fin.addCases_left, Fin.addCases_right]
        exact congrFun (columnReader_eq v low t k advice) q
    · have idx : Fin.natAdd 195 (Fin.natAdd 32 x) = Fin.natAdd 227 x := by
        apply Fin.ext
        change 195 + (32 + x.val) = 227 + x.val
        omega
      simp only [Function.comp_apply, bucketColumnTemplateSources, columnTailSources,
        Fin.append_right]
      rw [idx]
      simp only [ColumnReplay.stepInitialWith, ColumnReplay.initial, BucketLaunch.pair,
        Fin.addCases_right]
      exact congrFun (columnComparison_eq v low t k advice) x

/-- Read the complete chronological column template at its actual startup offsets. -/
theorem bucketColumnTemplateScalars_head (i : Fin 267) :
    Keys (bucketColumnTemplateSources i) =
      retainedBucketHead t k v advice low (Fin.natAdd 177 (Fin.castAdd 1492 i)) := by
  refine (congrFun (bucketColumnTemplateScalars_exact v low t k advice) i).trans ?_
  have index : Fin.natAdd 177 (Fin.castAdd 1492 i) =
      Fin.castAdd 201 (Fin.natAdd 163 (Fin.castAdd 480 (Fin.castAdd 544
        (Fin.natAdd 4 (Fin.natAdd 6 (Fin.castAdd 267 (Fin.natAdd 4 i))))))) := by
    apply Fin.ext
    change 177 + i.val = 163 + (4 + (6 + (4 + i.val)))
    omega
  rw [index]
  simp only [retainedBucketHead, NativeWeightedBucket.initialWith, BucketReplay.initialWith,
    Bucket.initialWith, AllColumns.initialWith, AllColumns.seedWith, OffsetSweep.columnInitialWith,
    OffsetSweep.initial, BucketLaunch.pair, Fin.addCases_left, Fin.addCases_right]

/-- One fixed writer materializes the whole retained chronological column template. -/
def bucketColumnTemplateStartupCode : Code .exact 42 := storeLaunch bucketColumnTemplateSources

/-- Fill the original 267-word interval in 535 ticks from the same scalar input as the
shared 195-word writer, preserving all memory outside this template. -/
theorem bucketColumnTemplateStartup_install {width : ℕ} (zero : v.1.val = 0)
    (head edge : ℕ) (mem : ℕ → ℕ) (hEdge : edge = (L).edge)
    (room : Fits width (head + 444)) :
    let lane := (positionNumber h h (numberedButterflyPosition h v)).val
    ∃ y, Exec width bucketColumnTemplateStartupCode
        (bucketGeometryStartupInitial head h low t k w advice.length lane edge
          (Program).length mem) y 535 ∧
      (∀ i : Fin 267, y.mem (head + 177 + i.val) =
        retainedBucketHead t k v advice low (Fin.natAdd 177 (Fin.castAdd 1492 i))) ∧
      (∀ a, a < head + 177 ∨ head + 444 ≤ a → y.mem a = mem a) := by
  intro lane
  obtain ⟨y, exec, writes, frame⟩ := storeLaunch_exec (width := width) bucketColumnTemplateSources
    (bucketGeometryScalars h low t k w advice.length lane edge (Program).length)
    (head + 177) mem rfl (by simpa only [Nat.add_assoc] using room)
  refine ⟨y, exec, fun i => ?_, frame⟩
  rw [writes, hEdge, show lane = v.2.val from bucketOwner_lane v zero]
  exact bucketColumnTemplateScalars_head v low t k advice i

end GeometryReadback

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
