/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBucketTerminalStartup
public import CslibFrontier.Computability.WordRAM.RegisterRow
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyNeighbors
import all CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryLocate
import all CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryRead
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOffsetSweep
import all CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryGeometry
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronological
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyNativeWeightedBucket
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedBucketBody
import all CslibFrontier.Computability.WordRAM.RegisterRow
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.GroupTheory.Perm.Fin

/-! # Native public sorted-memory startup for a retained bucket -/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
namespace SortedMemoryStartup

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.NativeWeightedBucket

namespace Carry

end Carry
namespace Bank

private abbrev edge : Fin 26 := 14

private def scan (stop length : Fin 24) : Fin 8 → Fin 24 :=
  ![stop, length, 8, 9, 10, 8, 8, 9]

private def columns : Fin 93 → Fin 24 :=
  Fin.append (![8, 2, 9, 9] : Fin 4 → Fin 24)
    (Fin.append
      (Fin.append (![8, 12, 3, 13, 14, 13, 8, 5, 8, 8, 8, 8, 8] : Fin 13 → Fin 24)
        (![6, 9, 17, 18, 19, 17, 18, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] :
          Fin 18 → Fin 24))
      (Fin.append
        (Fin.append (scan 9 9) (Fin.append (scan 17 16)
          (Fin.append (scan 18 7) (Fin.append (scan 19 7)
            (Fin.append (scan 17 16) (scan 18 7))))))
        (![8, 8, 8, 8, 8, 8, 8, 8, 9, 8] : Fin 10 → Fin 24)))

private def terminalAddress (h low k w : ℕ) : ℕ :=
  inputBase + ((h + low) * (h + low) * 2 ^ low) * (tickWidth 115 k w + memoryWidth h low w)

private def edgeAddress (h low k w src c : ℕ) : ℕ :=
  if src = 0 then 0 else inputBase + (2 + (decide (h - 1 ≤ c)).toNat) *
      inputPortSize h low 115 k w +
    (SlotDirection.cells h low + c) * (tickWidth 115 k w + memoryWidth h low w)

private def formed (h low k w src c target : ℕ) (mem : ℕ → ℕ) : Data 26 :=
  let addr := w + 1
  let last := 1 + addr + w + w
  ⟨Fin.append
    (![src, h, 2 ^ low, tickWidth 115 k w + memoryWidth h low w, inputBase, 2 ^ (h + low),
      SortedMemoryGeometry.skip h low 115 k w, w, 0, 1, 2, c, 2 ^ low * src,
      terminalAddress h low k w, 0, SlotDirection.cells h low, addr, 1 + addr,
      1 + addr + w, last, 0, (h + low) * (h + low) * 2 ^ low, h - 1, 0] : Fin 24 → ℕ)
    ![target, 1], mem⟩

private theorem apply_column {h low k w : ℕ} (v : Position h)
    (target : ℕ) (mem : ℕ → ℕ) (j : Fin 93) :
    let c := if hp : 0 < v.2.val then (Neighbors.carry v.2 hp).val else 0
    let x := formed h low k w v.2.val c target mem
    let L := SortedMemoryGeometry.layout v low 115 k w inputBase
    let loaded := SortedMemoryBucket.initial L h low 115 k w mem ⟨fun _ => 0, mem⟩
    Fin.castAdd 2 (columns j) ≠ edge →
    x.regs (Fin.castAdd 2 (columns j)) = loaded.regs (j.castAdd 89) := by
  intro c x L loaded away
  have term : L.terminal = terminalAddress h low k w := by
    simp only [L, SortedMemoryGeometry.layout, Chronological.physical, RelayScan.physical,
      Bool.toNat_false, Nat.zero_mul, Nat.add_zero, terminalAddress]
  have _basics : L.origin = 2 ^ low * v.2.val ∧
      L.stride = tickWidth 115 k w + memoryWidth h low w ∧ L.start = L.terminal ∧
      L.first = 0 ∧ L.stop = 2 ^ (h + low) := by
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have loadedReg : loaded.regs (j.castAdd 89) =
      (BucketLaunch.pair (⟨![0, 2 ^ low, 1, 1], mem⟩ : Data 4)
        (SortedMemoryBucket.stepInitial L h low 115 k w 0 mem)).regs j := by
    simp only [loaded, SortedMemoryBucket.initial, Chronological.OffsetSweep.initial,
      BucketLaunch.pair, Fin.addCases_left]
  rw [loadedReg]
  fin_cases j <;> first
    | exact (away rfl).elim
    | rfl
    | exact term.symm

private theorem physicalEdge {h low k w : ℕ} (v : Position h) (cursorZero : v.1.val = 0) :
    let c := if hp : 0 < v.2.val then (Neighbors.carry v.2 hp).val else 0
    (SortedMemoryGeometry.layout v low 115 k w inputBase).edge =
      edgeAddress h low k w v.2.val c := by
  intro c
  by_cases positive : 0 < v.2.val
  · simp only [c, SortedMemoryGeometry.layout, Chronological.physical, dite_eq_left positive,
      edgeAddress, ite_eq_right (Nat.ne_of_gt positive), RelayScan.physical, val_finRotate_symm,
      cursorZero, ite_true]
  · have zero : v.2.val = 0 := by omega
    simp only [SortedMemoryGeometry.layout, Chronological.physical, dite_eq_right positive,
      edgeAddress, ite_eq_left zero]

private theorem edgeColumn (j : Fin 93) (he : (columns j).castAdd 2 = edge) : j = 8 := by
  fin_cases j <;> first | rfl | (exfalso; exact (by decide : _ ≠ _) he)

private theorem actualEdgeColumn {h low k w : ℕ} (v : Position h) (mem : ℕ → ℕ) :
    let L := SortedMemoryGeometry.layout v low 115 k w inputBase
    (SortedMemoryBucket.initial L h low 115 k w mem ⟨fun _ => 0, mem⟩).regs
      ((8 : Fin 93).castAdd 89) = L.edge := rfl

end Bank

private theorem retainedSortedWord {h w : ℕ} (t k low : ℕ) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (mem : ℕ → ℕ) (i : Fin 93) :
    let L := SortedMemoryGeometry.layout v low 115 k w inputBase
    retainedBucketHead t k v advice low (Fin.natAdd 1735 (Fin.castAdd 19 (i.castAdd 89))) =
      (SortedMemoryBucket.initial L h low 115 k w mem ⟨fun _ => 0, mem⟩).regs
        (i.castAdd 89) := by
  intro L
  simp only [retainedBucketHead, NativeWeightedBucket.initialWith, BucketLaunch.pair,
    Fin.addCases_right, Fin.addCases_left]
  rw [show (SortedMemoryBucket.initial L h low 115 k w mem ⟨fun _ => 0, mem⟩).regs =
    (SortedMemoryBucket.initial L h low 115 k w (fun _ => 0)
      ⟨fun _ => 0, fun _ => 0⟩).regs by rfl]

/-- The sorted and chronological passes use the same incoming carry on a
positive lane. The sorted pass places zero in the unused edge cell at lane zero. -/
theorem sortedEdge_eq_chronological {h low k w : ℕ} (v : Position h) (fixedAt pre ticks : ℕ) :
    (SortedMemoryGeometry.layout v low 115 k w inputBase).edge =
      if v.2.val = 0 then 0 else
        (Chronological.physical v low 115 k w inputBase fixedAt pre ticks).edge := by
  by_cases zero : v.2.val = 0
  · simp only [SortedMemoryGeometry.layout, Chronological.physical, ite_eq_left zero]
    exact dite_eq_right (show ¬0 < v.2.val by omega)
  · simp only [SortedMemoryGeometry.layout, Chronological.physical, ite_eq_right zero,
      dite_eq_left (Nat.pos_of_ne_zero zero)]

end SortedMemoryStartup
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
