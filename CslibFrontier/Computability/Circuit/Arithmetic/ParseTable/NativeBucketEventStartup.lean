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

local notation "P" => Memory.ordinary program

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

private abbrev zero : Fin 19 := 0
private abbrev one : Fin 19 := 1
private abbrev two : Fin 19 := 2
private abbrev three : Fin 19 := 3
private abbrev six : Fin 19 := 4
private abbrev eight : Fin 19 := 5
private abbrev nine : Fin 19 := 6
private abbrev thirteen : Fin 19 := 7
private abbrev bitCount : Fin 19 := 8
private abbrev width : Fin 19 := 9
private abbrev bus : Fin 19 := 10
private abbrev eventOffset : Fin 19 := 11
private abbrev addressBits : Fin 19 := 12
private abbrev probeBits : Fin 19 := 13
private abbrev endProbe : Fin 19 := 14
private abbrev radix : Fin 19 := 15
private abbrev footer : Fin 19 := 16
private abbrev dst : Fin 19 := 17

private def setup : Code .exact 19 := ram_exact[
  bitCount ← one <<< bitCount; radix ← one <<< width; addressBits ← width + two;
  probeBits ← width + width; probeBits ← probeBits + two; endProbe ← probeBits + three;
  eventOffset ← #117; eventOffset ← eventOffset * bus; eventOffset ← eventOffset + width;
  eventOffset ← eventOffset + one]

private def controlColumns : List (Fin 17) := [0, 8, 1, 1]

private def tailColumns : List (Fin 17) :=
  [11, 0, 0, 0, 0, 0, 15, 0, 4, 5, 0, 0, 0, 0, 13, 12, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0,
    14, 3, 0, 1, 2, 0, 0, 1, 0, 0, 0, 5, 6, 7, 0, 0]

private def scalars : Code .exact 19 := .seq setup
  (.seq (RegisterRow.code controlColumns)
    (.seq (.op (.copy dst footer)) (RegisterRow.code tailColumns)))

private def scalarInitial (head low k w : ℕ) (mem : ℕ → ℕ) : Data 19 :=
  ⟨![0, 1, 2, 3, 6, 8, 9, 13, low, w, k, 0, 0, 0, 0, 0, head + 1454, head + 1255, 1], mem⟩

private def geometryCopy (head : ℕ) (mem : ℕ → ℕ) : Data 7 :=
  ⟨![head + 177, head + 1259, 195, 0, 0, 0, 0], mem⟩

/-- Install the scalar event reset words and copy the shared chronological datapath
from the already initialized first column. -/
def code : Code .exact 26 := NativeOrdered.followedBy scalars ArrayCopy.exactProgram

def initial (head low k w : ℕ) (mem : ℕ → ℕ) : Data 26 :=
  NativeOrdered.banks (scalarInitial head low k w mem) (geometryCopy head mem).regs

private def scalarReady (head low k w : ℕ) (mem : ℕ → ℕ) : Data 19 :=
  ⟨![0, 1, 2, 3, 6, 8, 9, 13, 2 ^ low, w, k, 117 * k + (w + 1), w + 2,
    EventOutput.probeWidth w, EventOutput.probeWidth w + 3, 2 ^ w, head + 1454, head + 1255, 1],
    mem⟩

private theorem setup_exec {W head low k w : ℕ} (mem : ℕ → ℕ)
    (bucketFit : Fits W (2 ^ low)) (radixFit : Fits W (2 ^ w))
    (offsetFit : Fits W (117 * k + (w + 1))) (probeFit : Fits W (EventOutput.probeWidth w + 3))
    (room : Fits W (head + 1497)) :
    Exec W setup (scalarInitial head low k w mem) (scalarReady head low k w mem) 10 := by
  let x := scalarInitial head low k w mem
  have unitAt : x.regs one = 1 := rfl
  have lowAt : x.regs bitCount = low := rfl
  have widthAt : x.regs width = w := rfl
  have twoAt : x.regs two = 2 := rfl
  have threeAt : x.regs three = 3 := rfl
  have kAt : x.regs bus = k := rfl
  have literal : Fits W 117 := room.of_le (by omega)
  have mulFit : Fits W (117 * k) := offsetFit.of_le (Nat.le_add_right ..)
  have sumFit : Fits W (117 * k + w) := offsetFit.of_le (by omega)
  have addressFit : Fits W (w + 2) := probeFit.of_le (by unfold EventOutput.probeWidth; omega)
  have doubledFit : Fits W (w + w) := probeFit.of_le (by unfold EventOutput.probeWidth; omega)
  have probe : w + w + 2 = EventOutput.probeWidth w := by unfold EventOutput.probeWidth; omega
  have limitFit : Fits W (EventOutput.probeWidth w) := probeFit.of_le (Nat.le_add_right ..)
  have base : 117 * k + w + 1 = 117 * k + (w + 1) := Nat.add_assoc ..
  have asPower (i : ℕ) : (1 : ℕ) <<< i = 2 ^ i := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  change Exec W setup x (scalarReady head low k w mem) 10
  refine WP.Exact.exec ?_
  wram_exec [setup, unitAt, lowAt, widthAt, twoAt, threeAt, kAt, asPower, bucketFit, radixFit,
    literal, mulFit, sumFit, addressFit, doubledFit, probe, limitFit, probeFit, base, offsetFit]
  apply Data.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

/-- The control and tail writers compute their public scalars in the native bank.
The intervening chronological image is untouched by these two writes. -/
private theorem scalars_exec {W head low k w : ℕ} (mem : ℕ → ℕ)
    (bucketFit : Fits W (2 ^ low)) (radixFit : Fits W (2 ^ w))
    (offsetFit : Fits W (117 * k + (w + 1))) (probeFit : Fits W (EventOutput.probeWidth w + 3))
    (room : Fits W (head + 1497)) :
    ∃ y, ExecWithin W scalars (scalarInitial head low k w mem) y 107 ∧
      (∀ i : Fin 4, y.mem (head + 1255 + i.val) = eventControl low i) ∧
      (∀ i : Fin 43, y.mem (head + 1454 + i.val) = eventTail k w i) ∧
      ∀ a, (a < head + 1255 ∨ head + 1259 ≤ a) →
        (a < head + 1454 ∨ head + 1497 ≤ a) → y.mem a = mem a := by
  let x := scalarReady head low k w mem
  have prep : ExecWithin W setup (scalarInitial head low k w mem) x 10 :=
    (setup_exec mem bucketFit radixFit offsetFit probeFit room).within
  have firstRoom : Fits W (x.regs RegisterRow.dest + controlColumns.length) := by
    change Fits W (head + 1255 + 4)
    exact room.of_le (by omega)
  obtain ⟨a, first, aMem, kept, _, aOne⟩ :=
    RegisterRow.exec controlColumns x rfl firstRoom
  have destination : a.regs footer = head + 1454 := kept 16
  let b := a.set dst (head + 1454)
  have move : ExecWithin W (.op (B := .exact) (.copy dst footer)) a b 1 := by
    change ExecWithin W (.op (.copy dst footer)) a (a.set dst (head + 1454)) 1
    rw [← destination]
    exact ExecWithin.copy
  have unit : b.regs RegisterRow.one = 1 :=
    (Data.set_regs_of_ne (by decide) _).trans aOne
  have footerRoom : Fits W (b.regs RegisterRow.dest + tailColumns.length) := by
    change Fits W (b.regs dst + 43)
    rw [show b.regs dst = head + 1454 from Data.set_regs_self .., Nat.add_assoc]
    exact room
  obtain ⟨y, second, yMem, _, _, _⟩ :=
    RegisterRow.exec tailColumns b unit footerRoom
  have address : b.regs RegisterRow.dest = head + 1454 := Data.set_regs_self ..
  have stable (i : Fin 17) : b.regs (i.castAdd 2) = x.regs (i.castAdd 2) := by
    have inequality : i.castAdd 2 ≠ dst := by
      intro eq
      exact i.isLt.not_ge (Nat.le_of_eq (congrArg Fin.val eq).symm)
    exact (Data.set_regs_of_ne inequality _).trans (kept i)
  have afterControl (j : Fin 4) : a.mem (head + 1255 + j.val) = eventControl low j := by
    rw [aMem]
    change ScratchInput.installPrefix mem _ (head + 1255) 4 (head + 1255 + j.val) = _
    rw [ScratchInput.installPrefix_read j.isLt]
    fin_cases j <;> rfl
  have keepTail (p : ℕ) (outside : p < head + 1454 ∨ head + 1497 ≤ p) :
      y.mem p = a.mem p := by
    rw [yMem, address]
    apply ScratchInput.installPrefix_outside
    exact outside
  refine ⟨y, prep.seq (first.seq (move.seq second)), ?_, ?_, ?_⟩
  · intro i
    rw [keepTail _ (.inl (by have := i.isLt; omega))]
    exact afterControl i
  · intro i
    rw [yMem, address]
    change ScratchInput.installPrefix a.mem _ (head + 1454) 43 (head + 1454 + i.val) = _
    rw [ScratchInput.installPrefix_read i.isLt]
    have values :
        RegisterRow.words b tailColumns = RegisterRow.words x tailColumns := by
      unfold RegisterRow.words
      exact List.map_congr_left (fun i _ => stable i)
    rw [values]
    fin_cases i <;> rfl
  · intro p beforeHead beforeTail
    rw [keepTail p beforeTail, aMem]
    apply ScratchInput.installPrefix_outside
    exact beforeHead

/-- Write the exact event startup at offsets 1255 through 1496. The only
memory input is the 195 live words shared by the column and event resets. -/
theorem code_exec {W h w : ℕ} (head t k low : ℕ) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (mem : ℕ → ℕ)
    (columns : ∀ i : Fin 195,
      mem (head + 177 + i.val) = retainedBucketHead t k v advice low (columnGeometryIndex i))
    (bucketFit : Fits W (2 ^ low)) (radixFit : Fits W (2 ^ w))
    (offsetFit : Fits W (117 * k + (w + 1))) (probeFit : Fits W (EventOutput.probeWidth w + 3))
    (room : Fits W (head + 1497)) :
    ∃ y, ExecWithin W code (initial head low k w mem) y 1476 ∧
      (∀ i : Fin 242,
        y.mem (head + 1255 + i.val) = retainedBucketHead t k v advice low (eventIndex i)) ∧
      ∀ a, a < head + 1255 ∨ head + 1497 ≤ a → y.mem a = mem a := by
  obtain ⟨mid, scalar, control, footer, outside⟩ :=
    scalars_exec mem bucketFit radixFit offsetFit probeFit room
  have sourceFit : Fits W (head + 177 + 195) := room.of_le (by omega)
  have copyFit : Fits W (head + 1259 + 195) := room.of_le (by omega)
  have oneFit : Fits W 1 := room.of_le (by omega)
  obtain ⟨z, copy, copied, _⟩ :=
    ArrayCopy.exec_exact_with_registers (geometryCopy head mid.mem) oneFit sourceFit copyFit
      (Or.inl (by change head + 177 + 195 ≤ head + 1259; omega))
  obtain ⟨y, run, same⟩ := NativeOrdered.followedBy_exec scalar copy
  have frame (a : ℕ) (exterior : a < head + 1259 ∨ head + 1454 ≤ a) :
      y.mem a = mid.mem a := by
    rw [same, copied]
    apply ArrayCopy.copyPrefix_outside
    rcases exterior with h | h <;> exact fun contra => by
      change head + 1259 ≤ a ∧ a < head + 1259 + 195 at contra
      omega
  refine ⟨y, run, ?_, ?_⟩
  · intro i
    refine Fin.addCases (m := 4) (n := 238) (fun j => ?_) (fun j => ?_) i
    · change y.mem (head + 1255 + j.val) = _
      rw [frame _ (.inl (by have := j.isLt; omega)), control j, control_read]
    · refine Fin.addCases (m := 195) (n := 43) (fun k' => ?_) (fun k' => ?_) j
      · have addr : head + 1255 + (Fin.natAdd 4 (k'.castAdd 43)).val = head + 1259 + k'.val := by
          change head + 1255 + (4 + k'.val) = _
          omega
        rw [addr, same, copied]
        change ArrayCopy.copyPrefix mid.mem (head + 177) (head + 1259) 195
          (head + 1259 + k'.val) = _
        rw [ArrayCopy.copyPrefix_read k'.isLt, outside _ (.inl (by have := k'.isLt; omega))
          (.inl (by have := k'.isLt; omega)), columns k']
        exact (retainedBucketHead_event_geometry t k low v advice k').symm
      · have atIdx : (Fin.natAdd 4 (Fin.natAdd 195 k') : Fin 242) = Fin.natAdd 199 k' :=
          Fin.ext (by change 4 + (195 + k'.val) = 199 + k'.val; omega)
        rw [atIdx]
        have addr : head + 1255 + (Fin.natAdd 199 k').val = head + 1454 + k'.val := by
          change head + 1255 + (199 + k'.val) = _
          omega
        rw [addr, frame _ (.inr (Nat.le_add_right ..)), footer k', tail_read]
  · intro p away
    rw [frame p (away.imp (by omega) (by omega)),
      outside p (away.imp_right (by omega)) (away.imp_left (by omega))]
end BucketEventStartup
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
