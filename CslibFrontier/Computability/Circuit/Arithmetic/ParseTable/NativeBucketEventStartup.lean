/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedBucketBody
public import CslibFrontier.Computability.WordRAM.RegisterRow
import all CslibFrontier.Computability.WordRAM.RegisterRow
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalAllColumns
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnReplay
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalEventCaller
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalEventReplay
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalProbe
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalCommand
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOffsetSweep
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnSweep
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedBucketBody
import all CslibFrontier.Computability.WordRAM.ExactNotation
import all CslibFrontier.Computability.WordRAM.ScratchInput
import CslibFrontier.Computability.WordRAM.Copy
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Native event startup from the bucket's shared chronological geometry -/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
namespace BucketEventStartup

open WordRAM PlacementTable
open WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.Chronological
open Butterfly.NativeWeightedBucket
open Butterfly.Chronological.Fetch
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program)

local notation "P" => program.map RegisterTrace.Jobs.Instruction.native

def eventIndex (i : Fin 242) : Fin 1936 :=
  ⟨1255 + i.val, by have := i.isLt; omega⟩

def columnGeometryIndex (i : Fin 195) : Fin 1936 :=
  ⟨177 + i.val, by have := i.isLt; omega⟩

private def eventControl (low : ℕ) : Fin 4 → ℕ := ![0, 2 ^ low, 1, 1]

private def eventTail (k w : ℕ) : Fin 43 → ℕ :=
  Fin.append (![117 * k + (w + 1)] : Fin 1 → ℕ)
    (Fin.append (Fin.append (![0, 0, 0, 0, 0, 2 ^ w, 0, 6, 8, 0, 0, 0] : Fin 12 → ℕ)
      (![0, EventOutput.probeWidth w, w + 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0] : Fin 14 → ℕ))
      (Fin.append (![EventOutput.probeWidth w + 3, 3, 0, 1, 2, 0, 0, 1] : Fin 8 → ℕ)
        (![0, 0, 0, 8, 9, 13, 0, 0] : Fin 8 → ℕ)))

private theorem event_bank {h w : ℕ} (t k low : ℕ) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (i : Fin 242) :
    retainedBucketHead t k v advice low (eventIndex i) =
      (OffsetSweep.eventInitialWith
        (Fetch.ProgramTape.backend (instructionArea h low 115 k w
          (Clock.bucketAdvice h low t advice v.2).length (P).length))
        (physical v low 115 k w inputBase (inputFixed h low 115 k w)
          (Clock.literals h low t advice).length t)
        low 115 k w (fun _ => 0) ⟨fun _ => 0, fun _ => 0⟩).regs (i.castAdd 238) := by
  have ix : eventIndex i = Fin.castAdd 201 (Fin.natAdd 163 (Fin.natAdd 1092
      (i.castAdd 238))) := Fin.ext (by change 1255 + i.val = 163 + (1092 + i.val); omega)
  rw [ix]
  simp only [retainedBucketHead, NativeWeightedBucket.initialWith, BucketReplay.initialWith,
    Bucket.initialWith, BucketLaunch.pair, Fin.addCases_left, Fin.addCases_right]

private theorem control_read {h w : ℕ} (t k low : ℕ) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (i : Fin 4) :
    retainedBucketHead t k v advice low (eventIndex (i.castAdd 238)) = eventControl low i := by
  rw [event_bank]
  simp only [OffsetSweep.eventInitialWith, OffsetSweep.initial, BucketLaunch.pair,
    Fin.addCases_left, eventControl]

/-- Event and column reset templates use the exact same 195-word selector and
datapath image at offset zero. This copy reads the retained column cells. -/
private theorem retainedBucketHead_event_geometry {h w : ℕ} (t k low : ℕ) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (i : Fin 195) :
    retainedBucketHead t k v advice low (eventIndex (Fin.natAdd 4 (i.castAdd 43))) =
      retainedBucketHead t k v advice low (columnGeometryIndex i) := by
  have ix : columnGeometryIndex i =
      Fin.castAdd 201 (Fin.natAdd 163 (Fin.castAdd 480 (Fin.castAdd 544 (Fin.natAdd 4
        (Fin.natAdd 6 (Fin.castAdd 267 (Fin.natAdd 4
          (Fin.castAdd 40 (Fin.castAdd 30 (i.castAdd 2)))))))))) :=
    Fin.ext (by change 177 + i.val = 163 + (4 + (6 + (4 + i.val))); omega)
  rw [event_bank, ix]
  rw [show i.castAdd 43 = Fin.castAdd 42 (i.castAdd 1) from Fin.ext rfl]
  simp only [retainedBucketHead, NativeWeightedBucket.initialWith, BucketReplay.initialWith,
    Bucket.initialWith, AllColumns.initialWith, AllColumns.seedWith, OffsetSweep.columnInitialWith,
    OffsetSweep.eventInitialWith, OffsetSweep.initial, ColumnReplay.stepInitialWith,
    ColumnReplay.initial, ColumnReplay.geometry, EventReplay.Caller.stepInitialWith,
    EventReplay.Caller.geometryInitial, EventReplay.Caller.layout, BucketLaunch.pair,
    Fin.addCases_left, Fin.addCases_right]

private theorem tail_read {h w : ℕ} (t k low : ℕ) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (i : Fin 43) :
    retainedBucketHead t k v advice low (eventIndex (Fin.natAdd 199 i)) = eventTail k w i := by
  rw [event_bank]
  fin_cases i <;> first
    | rfl
    | change 0 + EventOutput.probeWidth w + 3 = EventOutput.probeWidth w + 3
      simp

end BucketEventStartup
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
