/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedBucketBody
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedBucketBody
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyNativeWeightedBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketTerminal
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalHeader
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLaunch
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBatcher
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketEvents
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Numeric initialization of the original bucket terminal bank -/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors

open WordRAM WordRAM.RegisterTrace.Compiler Butterfly Butterfly.Layers
open Butterfly.NativeWeightedBucket Butterfly.Clock

private theorem finalCoordinates (h low : ℕ) :
    ((BucketTerminal.last h low).1.val = 2 ^ h - 1) ∧
    ((BucketTerminal.last h low).2.val = 2 ^ low - 1) := by
  let lane : Lane h := ⟨2 ^ h - 1, Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩
  let off : Offset low := ⟨2 ^ low - 1, Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩
  have row : Batcher.row lane off = Clock.finalPos h low := by
    apply Fin.ext
    change 2 ^ low - 1 + 2 ^ low * (2 ^ h - 1) = 2 ^ (h + low) - 1
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, pow_add, Nat.mul_comm (2 ^ h) (2 ^ low)]
    have bound := Nat.le_mul_of_pos_right (2 ^ low) (Nat.two_pow_pos h)
    have positive := Nat.two_pow_pos low
    omega
  have coord : BucketTerminal.last h low = (lane, off) := by
    unfold BucketTerminal.last
    rw [← row, Batcher.coordinates_row]
  rw [coord]
  exact ⟨rfl, rfl⟩

/-- A cursor-zero owner's numbered storage ordinal is its public lane number. -/
theorem bucketOwner_lane {h : ℕ} (v : Position h) (cursor : v.1.val = 0) :
    (positionNumber h h (numberedButterflyPosition h v)).val = v.2.val := by
  change ((BitString.equivFin h) ((BitString.equivFin h).symm v.2)).val +
    2 ^ h * v.1.val = v.2.val
  simp [cursor]

/-- The source and row-stride words needed by the terminal bank are independent of the
candidate. They use the occupied outgoing half of the physical cursor-zero packet. -/
def bucketTerminalSource (h low k w : ℕ) : ℕ :=
  inputBase + (decide (low = 0)).toNat *
    ((SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w))

/-- Numeric inputs shared by the terminal header and its two bounded word readers. -/
def bucketTerminalAddress (t fixedAt rowStart rows stride : ℕ) : ℕ :=
  if t = 0 then fixedAt else rowStart + (rows - 1) * stride

/-- The terminal check uses two adjacent header words and one final-lane guard. -/
def bucketTerminalWords (atWord k flag : ℕ) (j : Fin 19) : ℕ :=
  Fin.addCases
    (fun i : Fin 16 => Fin.addCases ![atWord + k, k, 0, 1, 2, 0, 0, 1]
      ![atWord + k + k, k, 0, 1, 2, 0, 0, 1] i) ![flag, 1, 0] j

/-- The final 19 startup words are exactly this simple numeric terminal row. -/
theorem retainedBucketHead_terminal {h w : ℕ} (t k low : ℕ) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (j : Fin 19) :
    retainedBucketHead t k v advice low (Fin.natAdd 1735 (Fin.natAdd 182 j)) =
      bucketTerminalWords
        (bucketTerminalAddress t (inputFixed h low 115 k w)
          (bucketTerminalSource h low k w) (2 ^ low)
          (tickWidth 115 k w + memoryWidth h low w)) k
        (decide (v.2.val = 2 ^ h - 1)).toNat j := by
  have addr : BucketTerminal.address v low 115 k w inputBase (inputFixed h low 115 k w) t =
      bucketTerminalAddress t (inputFixed h low 115 k w) (bucketTerminalSource h low k w)
        (2 ^ low) (tickWidth 115 k w + memoryWidth h low w) := by
    rw [BucketTerminal.address, bucketTerminalAddress, (finalCoordinates h low).2]
    rfl
  have flag : (decide (v.2 = (BucketTerminal.last h low).1)).toNat =
      (decide (v.2.val = 2 ^ h - 1)).toNat := by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, ← (finalCoordinates h low).1, Fin.val_inj]
  simp only [retainedBucketHead, NativeWeightedBucket.initialWith, BucketLaunch.pair,
    Fin.addCases_right, BucketTerminal.initial, addr, BucketTerminal.headerInput,
    BucketTerminal.controlInput, Chronological.Header.initial, PackedFieldScan.initial,
    bucketTerminalWords, flag]

private abbrev baseReg : Fin 10 := 0
private abbrev atReg : Fin 10 := 1
private abbrev busReg : Fin 10 := 2
private abbrev flagReg : Fin 10 := 3
private abbrev zeroReg : Fin 10 := 4
private abbrev oneReg : Fin 10 := 5
private abbrev twoReg : Fin 10 := 6
private abbrev dstReg : Fin 10 := 7
private abbrev endFirst : Fin 10 := 8
private abbrev endSecond : Fin 10 := 9

private def terminalPrefix : Code .exact 10 :=
  ram_exact[
    dstReg ← #1917; dstReg ← baseReg + dstReg;
    endFirst ← atReg + busReg; endSecond ← endFirst + busReg
  ]

private def storeBank {r : ℕ} (dstReg oneReg : Fin r) : List (Fin r) → Code .exact r
  | [] => .op (.copy dstReg dstReg)
  | src :: rest =>
    .seq (.seq (.op (.store dstReg src)) (.op (.exactBin .add dstReg dstReg oneReg)))
      (storeBank dstReg oneReg rest)

private theorem storeBank_exec {r width : ℕ} (dstReg oneReg : Fin r) (ne : oneReg ≠ dstReg)
    (regs : List (Fin r)) (x : Data r)
    (unit : x.regs oneReg = 1) (apart : ∀ r ∈ regs, r ≠ dstReg)
    (room : Fits width (x.regs dstReg + regs.length)) :
    ∃ y, Exec width (storeBank dstReg oneReg regs) x y (2 * regs.length + 1) ∧
      y.mem = writeWords x.mem (x.regs dstReg) (fun i : Fin regs.length => x.regs regs[i.val]) := by
  induction regs generalizing x with
  | nil =>
    exact ⟨x, Exec.copy_self, rfl⟩
  | cons src rest ih =>
    let x' := (x.write (x.regs dstReg) (x.regs src)).set dstReg (x.regs dstReg + 1)
    have first : Exec width (.seq (.op (.store dstReg src))
        (.op (.exactBin .add dstReg dstReg oneReg))) x x' 2 := by
      have fit : Fits width (x.regs dstReg + 1) :=
        room.of_le (Nat.add_le_add_left (Nat.succ_pos rest.length) (x.regs dstReg))
      have second : Exec width (.op (.exactBin .add dstReg dstReg oneReg))
          (x.write (x.regs dstReg) (x.regs src)) x' 1 := by
        wram_exec [unit, fit, Data.write_regs]
      exact Exec.store.seq second
    have one : x'.regs oneReg = 1 := by
      simpa only [x', Data.set_regs, Data.write_regs,
        Function.update_of_ne ne] using unit
    have dst : x'.regs dstReg = x.regs dstReg + 1 := Data.set_regs_self ..
    have fit : Fits width (x'.regs dstReg + rest.length) := by
      rw [dst, Nat.add_right_comm]
      exact room
    obtain ⟨y, tail, memory⟩ := ih x' one (fun r h => apart r (List.mem_cons_of_mem _ h)) fit
    refine ⟨y, ?_, ?_⟩
    · have run := first.seq tail
      simpa only [storeBank, List.length_cons, Nat.mul_add, Nat.mul_one,
        Nat.add_assoc, Nat.add_left_comm] using run
    · rw [memory, dst]
      let words (i : Fin (rest.length + 1)) := x.regs (src :: rest)[i.val]
      have store := writeWords_cons x.mem (x.regs dstReg) words
      refine Eq.trans ?_ store
      congr 1
      funext i
      have ne := apart (rest[i.val]) (List.mem_cons_of_mem _ (List.getElem_mem i.isLt))
      simp only [x', Data.set_regs, Data.write_regs, Function.update_of_ne ne]
      rfl

private def terminalSources : Fin 19 → Fin 10 :=
  ![endFirst, busReg, zeroReg, oneReg, twoReg, zeroReg, zeroReg, oneReg,
    endSecond, busReg, zeroReg, oneReg, twoReg, zeroReg, zeroReg, oneReg, flagReg, oneReg, zeroReg]

/-- The 19 terminal words come from the numeric row address, width and final-lane flag. -/
def bucketTerminalStartupCode : Code .exact 10 :=
  .seq terminalPrefix (storeBank dstReg oneReg (List.ofFn terminalSources))

/-- Supply the public geometry while leaving every working register unset. -/
def bucketTerminalStartupInitial (base atWord k flag : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨![base, atWord, k, flag, 0, 1, 2, 0, 0, 0], mem⟩

private theorem terminalPrefix_exec {width : ℕ} (base atWord k flag : ℕ) (mem : ℕ → ℕ)
    (headRoom : Fits width (base + 1936)) (endRoom : Fits width (atWord + k + k)) :
    let init := bucketTerminalStartupInitial base atWord k flag mem
    let out : Data 10 :=
      ⟨![base, atWord, k, flag, 0, 1, 2, base + 1917, atWord + k, atWord + k + k], mem⟩
    Exec width terminalPrefix init out 4 := by
  intro init out
  have lit : Fits width 1917 := headRoom.of_le (by omega)
  have start : Fits width (base + 1917) := headRoom.of_le (by omega)
  have first : Fits width (atWord + k) := endRoom.of_le (Nat.le_add_right ..)
  wram_exec [terminalPrefix, init, bucketTerminalStartupInitial, baseReg, atReg, busReg,
    dstReg, endFirst, endSecond, lit, start, first, endRoom]
  all_goals
    first
    | exact first
    | exact endRoom
    | apply Data.ext
      · funext i
        fin_cases i <;> rfl
      · rfl

/-- Install the terminal bank in exactly 43 ticks. No initial head words are read. -/
theorem bucketTerminalStartup_exec {width : ℕ} (base atWord k flag : ℕ) (mem : ℕ → ℕ)
    (headRoom : Fits width (base + 1936)) (endRoom : Fits width (atWord + k + k)) :
    ∃ y, Exec width bucketTerminalStartupCode
        (bucketTerminalStartupInitial base atWord k flag mem) y 43 ∧
      y.mem = writeWords mem (base + 1917) (bucketTerminalWords atWord k flag) := by
  have prefixRun := terminalPrefix_exec base atWord k flag mem headRoom endRoom
  let rowsOut := List.ofFn terminalSources
  have apart : ∀ r ∈ rowsOut, r ≠ dstReg := by
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    fin_cases i <;> decide
  let out : Data 10 :=
    ⟨![base, atWord, k, flag, 0, 1, 2, base + 1917, atWord + k, atWord + k + k], mem⟩
  have room : Fits width (out.regs dstReg + rowsOut.length) := by
    rw [show out.regs dstReg = base + 1917 from rfl, show rowsOut.length = 19 from
      List.length_ofFn, Nat.add_assoc]
    exact headRoom
  obtain ⟨y, exec, eq⟩ :=
    storeBank_exec dstReg oneReg (by decide) rowsOut out rfl apart room
  refine ⟨y, prefixRun.seq exec, ?_⟩
  rw [eq]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Assemble the original 19-word interval from public numeric geometry and the real
zero-cursor owner's ordinal. All cells outside that terminal interval are preserved. -/
theorem bucketTerminalStartup_install {h w width : ℕ} (t k low : ℕ)
    (v : Position h) (cursor : v.1.val = 0)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (base : ℕ) (mem : ℕ → ℕ)
    (headRoom : Fits width (base + 1936))
    (endRoom : Fits width
      (bucketTerminalAddress t (inputFixed h low 115 k w) (bucketTerminalSource h low k w)
        (2 ^ low) (tickWidth 115 k w + memoryWidth h low w) + k + k)) :
    let lane := (positionNumber h h (numberedButterflyPosition h v)).val
    let address := bucketTerminalAddress t (inputFixed h low 115 k w)
      (bucketTerminalSource h low k w) (2 ^ low) (tickWidth 115 k w + memoryWidth h low w)
    let flag := (decide (lane = 2 ^ h - 1)).toNat
    ∃ y, Exec width bucketTerminalStartupCode
        (bucketTerminalStartupInitial base address k flag mem) y 43 ∧
      (∀ j : Fin 19, y.mem (base + 1917 + j.val) =
        retainedBucketHead t k v advice low (Fin.natAdd 1735 (Fin.natAdd 182 j))) ∧
      (∀ i, (i < base + 1917 ∨ base + 1936 ≤ i) → y.mem i = mem i) := by
  intro lane address flag
  obtain ⟨y, exec, eq⟩ := bucketTerminalStartup_exec base address k flag mem headRoom endRoom
  refine ⟨y, exec, fun j => ?_, fun i outside => ?_⟩
  · rw [eq, writeWords_add_fin, retainedBucketHead_terminal]
    have laneEq : lane = v.2.val := bucketOwner_lane v cursor
    simp only [flag, laneEq, address]
  · rw [eq, writeWords_of_not_owns]
    simp only [Block.Owns]
    omega

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
