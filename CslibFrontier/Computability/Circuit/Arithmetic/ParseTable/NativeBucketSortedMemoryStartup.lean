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

private abbrev lane : Fin 7 := 0
private abbrev predecessor : Fin 7 := 1
/-- The computed carry index in the carry scan's register bank. -/
abbrev index : Fin 7 := 2
private abbrev mask : Fin 7 := 3
private abbrev found : Fin 7 := 4
private abbrev trial : Fin 7 := 5
private abbrev one : Fin 7 := 6

private def visit : Code .exact 7 := ram_exact[
  trial ← lane ^^^ mask;
  if trial = predecessor then [found ← one]
  else [index ← index + one; mask ← mask + mask; mask ← mask + one]]

/-- Search increasing physical carry types until the XOR route reaches the
preceding lane. The scan is used for nonzero lanes. -/
def code : Code .exact 7 :=
  .seq (.op (.exactBin .sub predecessor lane one)) (.loop (.lt found one) visit)

/-- The original lane is the scan's only scalar input. -/
@[expose] def initial (src : ℕ) (mem : ℕ → ℕ) : Data 7 :=
  ⟨![src, 0, 0, 1, 0, 0, 1], mem⟩

/-- The native scan returns the exact least physical carry index. The bit
mask and trial values fit inside the public lane radix. -/
theorem exec {W h : ℕ} (l : Lane h) (positive : 0 < l.val) (mem : ℕ → ℕ)
    (radix : Fits W (2 ^ h)) :
    ∃ y, ExecWithin W code (initial l.val mem) y (9 * h + 3) ∧
      y.regs index = (Neighbors.carry l positive).val ∧ y.mem = mem := by
  let c := (Neighbors.carry l positive).val
  have cLt : c < h := (Neighbors.carry l positive).isLt
  have reaches : l.val ^^^ (2 ^ (c + 1) - 1) = l.val - 1 :=
    (Nat.find_spec (Neighbors.exists_carry l positive)).2
  have misses {j : ℕ} (hj : j < c) : l.val ^^^ (2 ^ (j + 1) - 1) ≠ l.val - 1 := by
    intro equal
    exact (Nat.not_le_of_gt hj)
      (Nat.find_min' (Neighbors.exists_carry l positive) ⟨hj.trans cLt, equal⟩)
  let x := initial l.val mem
  let start := x.set predecessor (l.val - 1)
  have prior : Fits W (l.val - 1) := radix.of_le ((Nat.sub_le ..).trans l.isLt.le)
  have prep : ExecWithin W (.op (.exactBin .sub predecessor lane one)) x start 1 := by
    have source : x.regs lane = l.val := rfl
    have unit : x.regs one = 1 := rfl
    have enough : 1 ≤ l.val := positive
    wram_exec [source, unit, prior, enough]
  let I (j : ℕ) (s : Data 7) : Prop :=
    s.regs lane = l.val ∧ s.regs predecessor = l.val - 1 ∧ s.regs one = 1 ∧ s.mem = mem ∧
      ((j ≤ c ∧ s.regs index = j ∧ s.regs mask = 2 ^ (j + 1) - 1 ∧ s.regs found = 0) ∨
        (j = c + 1 ∧ s.regs index = c ∧ s.regs found = 1))
  let cost (j : ℕ) := 9 * (c + 1 - j)
  have live : I 0 start := ⟨rfl, rfl, rfl, rfl, .inl ⟨Nat.zero_le _, rfl, rfl, rfl⟩⟩
  have next (j : ℕ) (s : Data 7) (state : I j s) (go : (Cond.lt found one).Holds s) :
      ∃ j' z T, ExecWithin W visit s z T ∧ I j' z ∧ T + 2 + cost j' ≤ cost j := by
    obtain ⟨laneAt, prevAt, oneAt, memAt, active | stopped⟩ := state
    · obtain ⟨jLe, jAt, maskAt, foundAt⟩ := active
      let word := 2 ^ (j + 1) - 1
      let a := s.set trial (l.val ^^^ word)
      have hpow : 2 ^ (j + 1) ≤ 2 ^ h := Nat.pow_le_pow_right Nat.two_pos (by omega)
      have trialFit : Fits W (l.val ^^^ word) := radix.of_le (Nat.xor_lt_two_pow l.isLt
        ((Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one).trans_le hpow)).le
      have compute : ExecWithin W (.op (.exactBin .xor trial lane mask)) s a 1 := by
        wram_exec [a, word, laneAt, maskAt, trialFit]
      have testAt : a.regs trial = l.val ^^^ word := rfl
      have aRegs (i : Fin 7) (hi : i ≠ trial) : a.regs i = s.regs i := by
        simp only [a, Data.set_regs, Function.update_of_ne hi]
      have aPrev := (aRegs predecessor (by decide)).trans prevAt
      have aOne := (aRegs one (by decide)).trans oneAt
      by_cases atCarry : j = c
      · have test : (Cond.eq trial predecessor).Holds a := by
          rw [Cond.Holds, testAt, aPrev]
          dsimp only [word]
          rw [atCarry]
          exact reaches
        let z := a.set found 1
        have yes : ExecWithin W (.op (.copy found one) : Code .exact 7) a z 1 := by
          wram_exec [z, aOne]
        have step : ExecWithin W visit s z 7 :=
          (compute.seq (ExecWithin.branch_pos test yes)).mono (by decide)
        have kept (i : Fin 7) (hi : i ≠ found) (ht : i ≠ trial) : z.regs i = s.regs i := by
          simp only [z, Data.set_regs, Function.update_of_ne hi, aRegs i ht]
        refine ⟨c + 1, z, 7, step, ⟨(kept lane (by decide) (by decide)).trans laneAt,
          (kept predecessor (by decide) (by decide)).trans prevAt,
          (kept one (by decide) (by decide)).trans oneAt, memAt, .inr
          ⟨rfl, (kept index (by decide) (by decide)).trans (jAt.trans atCarry), rfl⟩⟩, ?_⟩
        simp [cost, atCarry]
      · have lt : j < c := lt_of_le_of_ne jLe atCarry
        have test : ¬(Cond.eq trial predecessor).Holds a := by
          rw [Cond.Holds, testAt, aPrev]
          exact misses lt
        have nextMask : word + word + 1 = 2 ^ (j + 1 + 1) - 1 := by
          rw [pow_succ]
          have := Nat.two_pow_pos (j + 1)
          dsimp only [word]
          omega
        have nextFit : Fits W (2 ^ (j + 1 + 1) - 1) := radix.of_le
          ((Nat.sub_le ..).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
        have doubleFit : Fits W (word + word) := nextFit.of_le (by rw [← nextMask]; omega)
        have counterFit : Fits W (j + 1) := radix.of_le (by
          have hp : h < 2 ^ h := Nat.lt_pow_self Nat.one_lt_two
          omega)
        let z := (a.set index (j + 1)).set mask (2 ^ (j + 1 + 1) - 1)
        have aIdx := (aRegs index (by decide)).trans jAt
        have aMask : a.regs mask = word := (aRegs mask (by decide)).trans maskAt
        have no : ExecWithin W (ram_exact[
            index ← index + one; mask ← mask + mask; mask ← mask + one]) a z 3 := by
          wram_exec [z, aIdx, aOne, aMask, nextMask, nextFit, doubleFit, counterFit]
          apply Data.ext
          · funext i
            fin_cases i <;> rfl
          · rfl
        have step : ExecWithin W visit s z 7 :=
          (compute.seq (ExecWithin.branch_neg test no)).mono (by decide)
        have kept (i : Fin 7) (hi : i ≠ index) (hm : i ≠ mask) (ht : i ≠ trial) :
            z.regs i = s.regs i := by
          simp only [z, Data.set_regs, Function.update_of_ne hi, Function.update_of_ne hm,
            aRegs i ht]
        refine ⟨j + 1, z, 7, step,
          ⟨(kept lane (by decide) (by decide) (by decide)).trans laneAt,
          (kept predecessor (by decide) (by decide) (by decide)).trans prevAt,
          (kept one (by decide) (by decide) (by decide)).trans oneAt, memAt, .inl
          ⟨lt, rfl, rfl, (kept found (by decide) (by decide) (by decide)).trans foundAt⟩⟩,
          ?_⟩
        dsimp only [cost]
        omega
    · obtain ⟨_, _, foundAt⟩ := stopped
      simp [Cond.Holds, foundAt, oneAt] at go
  obtain ⟨j, y, loop, state, stopped⟩ := ExecWithin.loop_potential_state I cost next live
  obtain ⟨_, _, oneAt, memAt, active | complete⟩ := state
  · obtain ⟨_, _, _, foundAt⟩ := active
    simp [Cond.Holds, foundAt, oneAt] at stopped
  · have bound : 1 + (cost 0 + 2) ≤ 9 * h + 3 := by dsimp [cost]; omega
    exact ⟨y, (prep.seq loop).mono bound, complete.2.1, memAt⟩


/-- The zero lane has no incoming carry. Supply a zero carry index in that
case and avoid subtracting from the lane. -/
def safeCode : Code .exact 7 :=
  .branch (.eq lane predecessor) (.op (.copy index index)) code

/-- Run the same carry startup for every original bucket lane. -/
theorem safe_exec {W h : ℕ} (l : Lane h) (mem : ℕ → ℕ) (radix : Fits W (2 ^ h)) :
    ∃ y, ExecWithin W safeCode (initial l.val mem) y (9 * h + 6) ∧
      y.regs index = (if nonzero : 0 < l.val then (Neighbors.carry l nonzero).val else 0) ∧
      y.mem = mem := by
  let x := initial l.val mem
  by_cases nonzero : 0 < l.val
  · have skip : ¬(Cond.eq lane predecessor).Holds x := by
      change ¬l.val = 0
      exact Nat.ne_of_gt nonzero
    obtain ⟨y, run, read, frame⟩ := exec l nonzero mem radix
    exact ⟨y, (ExecWithin.branch_neg skip run).mono (by omega),
      by simpa only [dite_eq_left nonzero] using read, frame⟩
  · have yes : (Cond.eq lane predecessor).Holds x := by
      change l.val = 0
      omega
    have run : ExecWithin W (.op (.copy index index) : Code .exact 7) x x 1 :=
      Exec.copy_self.within
    have read : x.regs index = (if hp : 0 < l.val then (Neighbors.carry l hp).val else 0) := by
      simpa only [dite_eq_right nonzero] using (show x.regs index = 0 from rfl)
    exact ⟨x, (ExecWithin.branch_pos yes run).mono (by omega), read, rfl⟩

end Carry
namespace Bank

private abbrev lane : Fin 26 := 0
private abbrev height : Fin 26 := 1
private abbrev bucket : Fin 26 := 2
private abbrev rowWidth : Fin 26 := 3
private abbrev base : Fin 26 := 4
private abbrev limit : Fin 26 := 5
private abbrev skip : Fin 26 := 6
private abbrev word : Fin 26 := 7
private abbrev zero : Fin 26 := 8
private abbrev one : Fin 26 := 9
private abbrev two : Fin 26 := 10
/-- The workspace cell loaded with the preceding stage's carry result. -/
abbrev carry : Fin 26 := 11
private abbrev origin : Fin 26 := 12
private abbrev terminal : Fin 26 := 13
private abbrev edge : Fin 26 := 14
private abbrev cells : Fin 26 := 15
private abbrev addressWidth : Fin 26 := 16
private abbrev addressEnd : Fin 26 := 17
private abbrev valueEnd : Fin 26 := 18
private abbrev initialEnd : Fin 26 := 19
private abbrev packet : Fin 26 := 20
private abbrev tmp : Fin 26 := 21
private abbrev previous : Fin 26 := 22

private def geometry : Code .exact 26 := ram_exact[
  origin ← bucket * lane; tmp ← cells - bucket; terminal ← tmp * rowWidth;
  terminal ← base + terminal; addressWidth ← word + one; addressEnd ← addressWidth + one;
  valueEnd ← addressEnd + word; initialEnd ← valueEnd + word]

private def positiveEdge : Code .exact 26 := ram_exact[
  tmp ← cells + height; packet ← tmp * rowWidth;
  edge ← two * packet;
  if carry < previous then [edge ← edge] else [edge ← edge + packet];
  edge ← base + edge; tmp ← cells + carry; tmp ← tmp * rowWidth; edge ← edge + tmp]

private def route : Code .exact 26 :=
  .branch (.eq lane zero) (.op (.copy edge zero)) positiveEdge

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

private def store : Code .exact 26 := RegisterRow.code (List.ofFn columns)

/-- Compute the sorted terminal and incoming row addresses and write the 93
live initial words. The carry index is transferred from the preceding scan. -/
def code : Code .exact 26 := .seq geometry (.seq route store)

/-- All scalar seed fields other than the lane and carry are public geometry. -/
@[expose] def initial (h low k w src carry target : ℕ) (mem : ℕ → ℕ) : Data 26 :=
  ⟨Fin.append
    (Function.update
      (![src, h, 2 ^ low, tickWidth 115 k w + memoryWidth h low w, inputBase, 2 ^ (h + low),
        SortedMemoryGeometry.skip h low 115 k w, w, 0, 1, 2, 0, 0, 0, 0,
        SlotDirection.cells h low, 0, 0, 0, 0, 0, 0, h - 1, 0] : Fin 24 → ℕ) 11 carry)
    ![target, 1], mem⟩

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



private theorem geometry_exec {W : ℕ} (h low k w src c target : ℕ) (mem : ℕ → ℕ)
    (srcLt : src < 2 ^ h)
    (radix : Fits W (2 ^ (h + low)))
    (packetFit : Fits W (inputBase + 4 * inputPortSize h low 115 k w)) :
    ExecWithin W geometry (initial h low k w src c target mem)
      (formed h low k w src c target mem) 8 := by
  let x := initial h low k w src c target mem
  let width := tickWidth 115 k w + memoryWidth h low w
  let cap :=  inputPortSize h low 115 k w
  let count := (h + low) * (h + low) * 2 ^ low
  have laneAt : x.regs lane = src := rfl
  have bucketAt : x.regs bucket = 2 ^ low := rfl
  have cellsAt : x.regs cells = SlotDirection.cells h low := rfl
  have widthAt : x.regs rowWidth = width := rfl
  have baseAt : x.regs base = inputBase := rfl
  have wordAt : x.regs word = w := rfl
  have oneAt : x.regs one = 1 := rfl
  have cellsEq : SlotDirection.cells h low = count + 2 ^ low := by
    rw [SlotDirection.cells, Nat.add_mul, Nat.one_mul]
  have roomMul : count ≤ SlotDirection.cells h low + h := by rw [cellsEq]; omega
  have widthPos : 0 < width := by dsimp only [width, memoryWidth]; omega
  have countLe : count ≤ cap := roomMul.trans (Nat.le_mul_of_pos_right _ widthPos)
  have countFit := packetFit.of_le (show count ≤ inputBase + 4 * cap by omega)
  have offsetLe : count * width ≤ cap := Nat.mul_le_mul_right _ roomMul
  have offsetFit := packetFit.of_le (show count * width ≤ inputBase + 4 * cap by omega)
  have termFit := packetFit.of_le (show inputBase + count * width ≤ inputBase + 4 * cap by omega)
  have originFit : Fits W (2 ^ low * src) := radix.of_le (by
    rw [pow_add, Nat.mul_comm (2 ^ h) (2 ^ low)]
    exact Nat.mul_le_mul_left _ srcLt.le)
  have publicWidth : 1 + (w + 1) + w + w ≤ width := by
    dsimp only [width, memoryWidth, Memory.fields]
    omega
  have hPos : 0 < SlotDirection.cells h low + h := by
    dsimp only [SlotDirection.cells]
    positivity
  have widthLe : width ≤ cap := Nat.le_mul_of_pos_left _ hPos
  have addressFit : Fits W (w + 1) := packetFit.of_le (by omega)
  have end₁Fit : Fits W (1 + (w + 1)) := packetFit.of_le (by omega)
  have end₂Fit : Fits W (1 + (w + 1) + w) := packetFit.of_le (by omega)
  have end₃Fit : Fits W (1 + (w + 1) + w + w) := packetFit.of_le (by omega)
  have endEq : w + 1 + 1 = 1 + (w + 1) := by omega
  have subEq : SlotDirection.cells h low - 2 ^ low = count := by rw [cellsEq]; omega
  have subOK : 2 ^ low ≤ SlotDirection.cells h low := by rw [cellsEq]; omega
  change ExecWithin W geometry x _ _
  wram_exec [geometry, laneAt, bucketAt, cellsAt, widthAt, baseAt, wordAt, oneAt, subEq, subOK,
    originFit, countFit, offsetFit, termFit, addressFit, endEq, end₁Fit, end₂Fit, end₃Fit]
  apply Data.ext
  · funext i
    fin_cases i <;> rfl
  · rfl


private theorem route_exec {W : ℕ} (h low k w src c target : ℕ) (mem : ℕ → ℕ)
    (carryLt : c < h)
    (room : Fits W (inputBase + 4 * inputPortSize h low 115 k w)) :
    let x := formed h low k w src c target mem
    ∃ y, ExecWithin W route x y 16 ∧
      y.regs edge = edgeAddress h low k w src c ∧ y.mem = mem ∧
      ∀ i, i ≠ edge → i ≠ packet → i ≠ tmp → y.regs i = x.regs i := by
  intro x
  have laneAt : x.regs lane = src := rfl
  have zeroAt : x.regs zero = 0 := rfl
  by_cases noCarry : src = 0
  · let y := x.set edge 0
    have yes : (Cond.eq lane zero).Holds x := by rw [Cond.Holds, laneAt, zeroAt, noCarry]
    have copy : ExecWithin W (.op (.copy edge zero) : Code .exact 26) x y 1 := by
      wram_exec [zeroAt]
    refine ⟨y, (ExecWithin.branch_pos yes copy).mono (by decide), ?_, rfl, ?_⟩
    · rw [show y.regs edge = 0 from rfl, edgeAddress, ite_eq_left noCarry]
    · intro i hi _ _
      simp only [y, Data.set_regs, Function.update_of_ne hi]
  · let width := tickWidth 115 k w + memoryWidth h low w
    let C := SlotDirection.cells h low
    let D := inputPortSize h low 115 k w
    let bias := if c < h - 1 then 2 * D else 2 * D + D
    let addr := (C + c) * width
    let y := ((x.set packet D).set tmp addr).set edge (inputBase + bias + addr)
    have carryAt : x.regs carry = c := rfl
    have previousAt : x.regs previous = h - 1 := rfl
    have widthAt : x.regs rowWidth = width := rfl
    have baseAt : x.regs base = inputBase := rfl
    have cellsAt : x.regs cells = C := rfl
    have heightAt : x.regs height = h := rfl
    have twoAt : x.regs two = 2 := rfl
    have portEq : (C + h) * width = D := rfl
    have payloadPos : 0 < width := by dsimp only [width, memoryWidth]; omega
    have cellsLe : C + h ≤ D := by
      rw [← portEq]
      exact Nat.le_mul_of_pos_right _ payloadPos
    have addrLe : addr ≤ D := Nat.mul_le_mul_right _ (Nat.add_le_add_left carryLt.le _)
    have biasLe : bias ≤ 3 * D := by dsimp only [bias]; split <;> omega
    have cellsFit : Fits W (C + h) := room.of_le (by omega)
    have packetFit : Fits W D := room.of_le (by omega)
    have bound₂ : Fits W (2 * D) := room.of_le (by omega)
    have bound₃ : Fits W (2 * D + D) := room.of_le (by omega)
    have biased₂ : Fits W (inputBase + 2 * D) := room.of_le (by omega)
    have biased₃ : Fits W (inputBase + (2 * D + D)) := room.of_le (by omega)
    have carryFit : Fits W (C + c) := room.of_le (by omega)
    have addrFit : Fits W addr := room.of_le (by omega)
    have full₂ : Fits W (inputBase + 2 * D + addr) := room.of_le (by omega)
    have full₃ : Fits W (inputBase + (2 * D + D) + addr) := room.of_le (by omega)
    have address : inputBase + bias + addr = edgeAddress h low k w src c := by
      rw [edgeAddress, ite_eq_right noCarry]
      change _ = inputBase + (2 + (decide (h - 1 ≤ c)).toNat) * D + addr
      by_cases test : c < h - 1
      · have no : ¬h - 1 ≤ c := Nat.not_le_of_lt test
        simp only [bias, ite_eq_left test, decide_false, no, Bool.toNat_false, Nat.add_zero]
      · have yes : h - 1 ≤ c := Nat.le_of_not_gt test
        simp only [bias, ite_eq_right test, decide_true, yes, Bool.toNat_true]
        omega
    have step : ExecWithin W positiveEdge x y 14 := by
      by_cases check : c < h - 1
      · wram_exec [positiveEdge, laneAt, carryAt, previousAt, widthAt, baseAt, cellsAt, heightAt,
          twoAt, portEq, check, cellsFit, packetFit, bound₂, biased₂, carryFit, addrFit,
          full₂]
        apply Data.ext
        · funext i
          fin_cases i <;> first | rfl | simp [y, bias, check, addr]
        · rfl
      · wram_exec [positiveEdge, laneAt, carryAt, previousAt, widthAt, baseAt, cellsAt, heightAt,
          twoAt, portEq, check, cellsFit, packetFit, bound₂, bound₃, biased₃, carryFit,
          addrFit, full₃]
        apply Data.ext
        · funext i
          fin_cases i <;> first | rfl | simp [y, bias, check, addr]
        · rfl
    have notZero : ¬(Cond.eq lane zero).Holds x := by
      rw [Cond.Holds, laneAt, zeroAt]
      exact noCarry
    refine ⟨y, (ExecWithin.branch_neg notZero step).mono (by decide), ?_, rfl, ?_⟩
    · exact address
    · intro i hi hp ht
      simp only [y, Data.set_regs, Function.update_of_ne hi, Function.update_of_ne hp,
        Function.update_of_ne ht]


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

private theorem spare (j : Fin 93) :
    (columns j).castAdd 2 ≠ packet ∧ (columns j).castAdd 2 ≠ tmp := by
  fin_cases j <;> decide

private theorem edgeColumn (j : Fin 93) (he : (columns j).castAdd 2 = edge) : j = 8 := by
  fin_cases j <;> first | rfl | (exfalso; exact (by decide : _ ≠ _) he)

private theorem actualEdgeColumn {h low k w : ℕ} (v : Position h) (mem : ℕ → ℕ) :
    let L := SortedMemoryGeometry.layout v low 115 k w inputBase
    (SortedMemoryBucket.initial L h low 115 k w mem ⟨fun _ => 0, mem⟩).regs
      ((8 : Fin 93).castAdd 89) = L.edge := rfl

/-- From the completed carry scan, compute the addresses and write the
original sorted-memory template's entire live row. -/
theorem exec {W h low k w : ℕ} (v : Position h) (cursorZero : v.1.val = 0)
    (target : ℕ) (mem : ℕ → ℕ) (radix : Fits W (2 ^ (h + low)))
    (packetFit : Fits W (inputBase + 4 * inputPortSize h low 115 k w))
    (room : Fits W (target + 93)) :
    let c := if hp : 0 < v.2.val then (Neighbors.carry v.2 hp).val else 0
    let L := SortedMemoryGeometry.layout v low 115 k w inputBase
    let sorted := SortedMemoryBucket.initial L h low 115 k w mem ⟨fun _ => 0, mem⟩
    ∃ y, ExecWithin W code (initial h low k w v.2.val c target mem) y 211 ∧
      (∀ i : Fin 93, y.mem (target + i.val) = sorted.regs (i.castAdd 89)) ∧
      ∀ a, a < target ∨ target + 93 ≤ a → y.mem a = mem a := by
  intro c L sorted
  have hCarry : c < h := by
    dsimp only [c]
    split
    · exact (Neighbors.carry v.2 _).isLt
    · exact Nat.zero_lt_of_lt v.1.isLt
  have address := geometry_exec h low k w v.2.val c target mem v.2.isLt radix packetFit
  obtain ⟨x, routeRun, edgeAt, xMem, kept⟩ := route_exec h low k w v.2.val c target mem
    hCarry packetFit
  have destAt : x.regs (RegisterRow.dest (r := 24)) = target :=
    kept _ (by decide) (by decide) (by decide)
  have oneAt : x.regs (RegisterRow.one (r := 24)) = 1 :=
    kept _ (by decide) (by decide) (by decide)
  have storeRoom : Fits W (x.regs (RegisterRow.dest (r := 24)) +
      (List.ofFn columns).length) := by
    rw [destAt, List.length_ofFn]
    exact room
  obtain ⟨y, write, image, _, _, _⟩ := RegisterRow.exec (List.ofFn columns) x oneAt
    storeRoom
  have data : RegisterRow.words x (List.ofFn columns) =
      List.ofFn (fun j : Fin 93 => sorted.regs (j.castAdd 89)) := by
    rw [RegisterRow.words, List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    by_cases atEdge : (columns j).castAdd 2 = edge
    · have same := edgeColumn j atEdge
      subst j
      exact edgeAt.trans ((physicalEdge v cursorZero).symm.trans (actualEdgeColumn v mem).symm)
    · change x.regs ((columns j).castAdd 2) = _
      rw [kept _ atEdge (spare j).1 (spare j).2]
      exact apply_column v target mem j atEdge
  rw [List.length_ofFn] at write image
  rw [data, destAt, xMem] at image
  refine ⟨y, address.seq (routeRun.seq write), ?_, ?_⟩
  · intro i
    rw [image, ScratchInput.installPrefix_read i.isLt]
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),
      List.getElem_ofFn]
  · intro a outside
    rw [image]
    exact ScratchInput.installPrefix_outside outside


end Bank

private abbrev carryBank : Fin 7 ↪ Fin 33 := Fin.castAddEmb 26
private abbrev rowBank : Fin 26 ↪ Fin 33 := Fin.natAddEmb 7

private def transfer : Code .exact 33 :=
  .op (.copy (rowBank Bank.carry) (carryBank Carry.index))

/-- Find the incoming carry, compute the sorted-memory geometry, and write the
93 live head words on the same memory. -/
def code : Code .exact 33 :=
  .seq (Carry.safeCode.rename carryBank) (.seq transfer (Bank.code.rename rowBank))

/-- Seed the carry scan with the original ordinal and keep the row's carry cell
empty until the native transfer. The remaining scalar fields are public. -/
def initial (h low k w ordinal head : ℕ) (mem : ℕ → ℕ) : Data 33 :=
  Data.banks (Carry.initial ordinal mem)
    (Bank.initial h low k w ordinal 0 (head + 1735) mem).regs

private theorem bankInitial_same (h low k w lane c target : ℕ) (mem : ℕ → ℕ)
    (i : Fin 26) (away : i ≠ Bank.carry) :
    (Bank.initial h low k w lane 0 target mem).regs i =
      (Bank.initial h low k w lane c target mem).regs i := by
  revert away
  refine Fin.addCases (m := 24) (n := 2) (fun j different => ?_) (fun j _ => ?_) i
  · have ne : j ≠ 11 := fun he => different (he ▸ rfl)
    simp only [Bank.initial, Fin.append_left, Function.update_of_ne ne]
  · simp only [Bank.initial, Fin.append_right]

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

/-- The native carry index remains in the left register bank after the row write. -/
abbrev carryReg : Fin 33 := Carry.index.castAdd 26

/-- The sorted-memory bank retains the computed incoming edge at offset 1743. -/
theorem retainedSortedEdge {h w : ℕ} (t k low : ℕ) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) :
    retainedBucketHead t k v advice low (1743 : Fin 1936) =
      (SortedMemoryGeometry.layout v low 115 k w inputBase).edge :=
  (retainedSortedWord t k low v advice (fun _ => 0) 8).trans
    (Bank.actualEdgeColumn v (fun _ => 0))

/-- Install the entire live sorted-memory interval of the original head. The
cursor-zero owner's original numeric ordinal determines both its lane and
the actual incoming carry. All other head and tape cells are preserved. -/
theorem exec {W h w : ℕ} (t k low : ℕ) (v : Position h) (cursorZero : v.1.val = 0)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (head : ℕ) (mem : ℕ → ℕ)
    (radix : Fits W (2 ^ (h + low)))
    (packetFit : Fits W (inputBase + 4 * inputPortSize h low 115 k w))
    (headFit : Fits W (head + 1828)) :
    let ordinal := (positionNumber h h (numberedButterflyPosition h v)).val
    ∃ y, ExecWithin W code (initial h low k w ordinal head mem) y (9 * h + 218) ∧
      y.regs carryReg = (if hp : 0 < v.2.val then (Neighbors.carry v.2 hp).val else 0) ∧
      (∀ i : Fin 93, y.mem (head + 1735 + i.val) =
        retainedBucketHead t k v advice low (Fin.natAdd 1735 (Fin.castAdd 19 (i.castAdd 89)))) ∧
      ∀ a, a < head + 1735 ∨ head + 1828 ≤ a → y.mem a = mem a := by
  intro ordinal
  have laneEq : ordinal = v.2.val := bucketOwner_lane v cursorZero
  have smallRadix : Fits W (2 ^ h) := radix.of_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
  obtain ⟨carryOut, first, read, unchanged⟩ := Carry.safe_exec v.2 mem smallRadix
  let c := if hp : 0 < v.2.val then (Neighbors.carry v.2 hp).val else 0
  let x := initial h low k w ordinal head mem
  have leftView : x.comap carryBank = Carry.initial v.2.val mem := by
    rw [← laneEq]
    apply Data.ext
    · funext i
      change Fin.addCases (motive := fun _ => ℕ) (Carry.initial ordinal mem).regs
        (Bank.initial h low k w ordinal 0 (head + 1735) mem).regs (i.castAdd 26) =
          (Carry.initial ordinal mem).regs i
      exact Fin.addCases_left i
    · rfl
  let mid := carryOut.extend carryBank x
  have carryRun : ExecWithin W (Carry.safeCode.rename carryBank) x mid (9 * h + 6) :=
    ExecWithin.rename carryBank.injective (leftView.symm ▸ first)
  have carryAt : mid.regs (carryBank Carry.index) = c :=
    (Data.extend_regs_of_eq carryBank.injective carryOut x Carry.index _ rfl).trans read
  let entered := mid.set (rowBank Bank.carry) c
  have moved : ExecWithin W transfer mid entered 1 := by
    change ExecWithin W transfer mid (mid.set (rowBank Bank.carry) c) 1
    rw [← carryAt]
    exact ExecWithin.copy
  have fromBefore (i : Fin 26) : mid.regs (rowBank i) =
      (Bank.initial h low k w ordinal 0 (head + 1735) mem).regs i := by
    rw [Data.extend_regs_of_forall_ne carryOut x _]
    · change Fin.addCases (motive := fun _ => ℕ) (Carry.initial ordinal mem).regs
        (Bank.initial h low k w ordinal 0 (head + 1735) mem).regs (Fin.natAdd 7 i) =
        (Bank.initial h low k w ordinal 0 (head + 1735) mem).regs i
      exact Fin.addCases_right i
    · intro j eq
      have same := congrArg Fin.val eq
      change j.val = 7 + i.val at same
      have := j.isLt
      omega
  have rightView : entered.comap rowBank = Bank.initial h low k w v.2.val c (head + 1735) mem := by
    apply Data.ext
    · funext i
      by_cases atCarry : i = Bank.carry
      · subst i
        rw [Data.comap_regs, show entered.regs (rowBank Bank.carry) = c from rfl]
        rfl
      · have neq : rowBank i ≠ rowBank Bank.carry := fun he => atCarry (rowBank.injective he)
        rw [Data.comap_regs, show entered.regs (rowBank i) = mid.regs (rowBank i) by
          simp only [entered, Data.set_regs, Function.update_of_ne neq], fromBefore, laneEq]
        exact bankInitial_same h low k w v.2.val c (head + 1735) mem i atCarry
    · exact unchanged
  have rowFit : Fits W (head + 1735 + 93) := by simpa only [Nat.add_assoc] using headFit
  obtain ⟨out, last, row, frame⟩ :=
    Bank.exec v cursorZero (head + 1735) mem radix packetFit rowFit
  let y := out.extend rowBank entered
  have written : ExecWithin W (Bank.code.rename rowBank) entered y 211 :=
    ExecWithin.rename rowBank.injective (rightView.symm ▸ last)
  have memEq : y.mem = out.mem := rfl
  have keptCarry : y.regs carryReg = entered.regs carryReg :=
    Data.extend_regs_of_forall_ne out entered _ fun j equal => by
      have same := congrArg Fin.val equal
      change 7 + j.val = 2 at same
      omega
  have carryMem : entered.regs carryReg = mid.regs carryReg := by
    simp only [entered, Data.set_regs,
      Function.update_of_ne (by decide : carryReg ≠ rowBank Bank.carry)]
  refine ⟨y, (carryRun.seq (moved.seq written)).mono (by omega),
    keptCarry.trans (carryMem.trans carryAt), ?_, ?_⟩
  · intro i
    rw [memEq]
    exact (row i).trans (retainedSortedWord t k low v advice mem i).symm
  · intro a away
    rw [memEq]
    exact frame a (by simpa only [Nat.add_assoc] using away)


end SortedMemoryStartup
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
