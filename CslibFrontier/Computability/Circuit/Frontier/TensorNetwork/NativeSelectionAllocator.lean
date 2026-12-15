/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionTotals
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.PreservesMask

/-!
# Native allocation of the selected shrinking inputs

The program computes the lane count and initial volume, sums the successive block
contributions, and locates the guessing, raw-index, shape and first writable intervals.
It runs once per input dimension and reads no memory.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Allocator

open WordRAM Geometry ShrinkVertexStep BlockTables

private abbrev rem : Fin 19 := 0
private abbrev vol : Fin 19 := 1
private abbrev width : Fin 19 := 2
private abbrev divBy : Fin 19 := 3
private abbrev total : Fin 19 := 4
private abbrev tmp : Fin 19 := 5
private abbrev zero : Fin 19 := 6
private abbrev one : Fin 19 := 7
private abbrev nodes : Fin 19 := 8
private abbrev suffix : Fin 19 := 9
private abbrev laneCount : Fin 19 := 10
private abbrev row : Fin 19 := 11
abbrev guess : Fin 19 := 12
abbrev raw : Fin 19 := 13
abbrev shapes : Fin 19 := 14
abbrev wb : Fin 19 := 15
private abbrev grid : Fin 19 := 16
private abbrev base : Fin 19 := 17
abbrev height : Fin 19 := 18

private def beginCode : Code .exact 19 := ram_exact[
  height ← rem * laneCount; height ← height + suffix; vol ← one <<< height;
  vol ← nodes * vol; tmp ← rem * row; guess ← base + tmp]

private def body : Code .exact 19 := ram_exact[
  tmp ← vol / width; total ← total + tmp; vol ← vol / divBy; rem ← rem - one]

private def loop : Code .exact 19 := .loop (.lt zero rem) body

private def finish : Code .exact 19 := ram_exact[
  raw ← total * raw; raw ← guess + raw;
  shapes ← total * shapes; shapes ← raw + shapes; wb ← shapes + grid]

/-- A fixed register bank and program for every choice of tables, size and depth. -/
def code : Code .exact 19 := .seq beginCode (.seq loop finish)

variable {K D : Type} [Fintype D]

@[expose] def initial (T : BlockTables K D) (i t : Params) (base suffix depth n : ℕ)
    (mem : ℕ → ℕ) : Data 19 :=
  let bits := laneBits T.port 0 T.degrees
  let fixed : Data 19 :=
    ⟨![0, 0, 2 ^ bits, divisor T.degrees, 0, 0, 0, 1, n, 0, bits, rowSize i t T, 0,
      guessUnit T, indexUnit T, 0, (T.grid.resolution + 1) * (T.grid.resolution + 1), 0, 0], mem⟩
  ((fixed.set 0 depth).set (9 : Fin 19) suffix).set (17 : Fin 19) base

/-- Public addresses produced by the allocator, in the order consumed by the root driver. -/
structure Addresses (x : Data 19) (h g r s b : ℕ) : Prop where
  lanes : x.regs height = h
  guessing : x.regs guess = g
  indices : x.regs raw = r
  shape : x.regs shapes = s
  widths : x.regs wb = b

private theorem loop_exec {w W d : ℕ} (hW : 0 < W) (hd : 0 < d) (k volume acc : ℕ)
    (x : Data 19) (kAt : x.regs rem = k) (volAt : x.regs vol = volume)
    (sumAt : x.regs total = acc) (wAt : x.regs width = W) (dAt : x.regs divBy = d)
    (zAt : x.regs zero = 0) (oAt : x.regs one = 1)
    (kFit : Fits w k) (volFit : Fits w volume) (endFit : Fits w (acc + tapeScale W d k volume)) :
    ∃ y, ExecWithin w loop x y (6 * k + 2) ∧ y.regs total = acc + tapeScale W d k volume ∧
      y.mem = x.mem := by
  induction k generalizing volume acc x with
  | zero =>
    refine ⟨x, ExecWithin.loop_exit ?_, by simpa [tapeScale] using sumAt, rfl⟩
    change ¬ x.regs zero < x.regs rem
    simp [zAt, kAt]
  | succ k ih =>
    have accFit : Fits w (acc + volume / W) := endFit.of_le (by simp [tapeScale])
    have qFit := volFit.of_le (Nat.div_le_self volume W)
    have nextFit := volFit.of_le (Nat.div_le_self volume d)
    have restFit := kFit.of_le (Nat.le_succ k)
    let y := (((x.set tmp (volume / W)).set total (acc + volume / W)).set vol
      (volume / d)).set rem k
    have first : Exec w body x y 4 := by
      apply WP.Exact.exec
      wram_exec [body, kAt, volAt, sumAt, wAt, dAt, oAt, qFit, nextFit, accFit, restFit, hW, hd]
      rfl
    obtain ⟨z, later, result, saved⟩ := ih (volume / d) (acc + volume / W) y rfl rfl rfl
      wAt dAt zAt oAt restFit nextFit (by simpa [tapeScale, Nat.add_assoc] using endFit)
    have guard : (Cond.lt zero rem).Holds x := by
      change x.regs zero < x.regs rem
      simp [zAt, kAt]
    exact ⟨z, (ExecWithin.loop_iter guard first.within later).mono (by omega),
      by simpa [Nat.add_assoc, tapeScale] using result, saved⟩

private theorem tapeScale_le {W d : ℕ} (hw : 2 ≤ W) (hd : 2 ≤ d) (k volume : ℕ) :
    tapeScale W d k volume ≤ volume := by
  induction k generalizing volume with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have half (b : ℕ) (h : 2 ≤ b) : volume / b * 2 ≤ volume :=
      (Nat.mul_le_mul_left _ h).trans (Nat.div_mul_le_self ..)
    have first := half W hw
    have child := half d hd
    have rest := ih (volume / d)
    simp only [tapeScale]
    omega

/-- Compute all four consecutive start addresses directly from public input sizes. The
depth controls a single loop of six ticks per block, including the branch. -/
theorem exec [Field K] [DecidableEq D] (T : BlockTables K D) (v : T.Valid) (i t : Params)
    (b r depth n : ℕ) (hn : 0 < n) (mem : ℕ → ℕ) {w : ℕ} :
    let h := T.inputLanes r depth
    let g := b + rowSize i t T * depth
    let p := g + guessSize T r depth n
    let s := inputEnd T i t b r depth n
    let endAddr := s + (T.grid.resolution + 1) * (T.grid.resolution + 1)
    Fits w (n * 2 ^ h) → Fits w endAddr →
    ∃ y, ExecWithin w code (initial T i t b r depth n mem) y (6 * depth + 13) ∧
      Addresses y h g p s endAddr ∧ y.mem = mem := by
  intro h g p s endAddr volumeFit room
  let bits := laneBits T.port 0 T.degrees
  let W := 2 ^ bits
  let d := divisor T.degrees
  let V := n * 2 ^ h
  let mass := tapeScale W d depth V
  let x := initial T i t b r depth n mem
  have bitPos : 0 < bits := by
    dsimp [bits]
    rw [degrees_cons v]
    simp only [laneBits]
    omega
  have twoW : 2 ≤ W := Nat.le_self_pow bitPos.ne' _
  have scaleFit : Fits w mass := volumeFit.of_le (tapeScale_le twoW v.positions.le _ _)
  have hEq : depth * bits + r = h := (T.inputLanes_eq r depth).symm
  have spanFit := volumeFit.of_le (Nat.le_mul_of_pos_left _ hn)
  have heightFit := spanFit.of_le (Nat.lt_two_pow_self (n := h)).le
  have dhFit := heightFit.of_le (hEq ▸ Nat.le_add_right (depth * bits) r)
  have depthFit := dhFit.of_le (Nat.le_mul_of_pos_right _ bitPos)
  have sEq : s = p + indexSize T r depth n := rfl
  have gFit : Fits w g := room.of_le (by omega :
    g ≤ s + (T.grid.resolution + 1) * (T.grid.resolution + 1))
  have rowEq : depth * rowSize i t T = rowSize i t T * depth := Nat.mul_comm ..
  have rowFit := gFit.of_le (Nat.le_add_left (rowSize i t T * depth) b)
  have shift : 1 <<< h = 2 ^ h := by simp [Nat.shiftLeft_eq]
  let y := (((((x.set height (depth * bits)).set height h).set vol (2 ^ h)).set vol V).set tmp
    (rowSize i t T * depth)).set guess g
  have beginRun : Exec w beginCode x y 6 := by
    have a : x.regs rem = depth := rfl
    have b₀ : x.regs laneCount = bits := rfl
    have e : x.regs suffix = r := rfl
    have f : x.regs nodes = n := rfl
    have z : x.regs base = b := rfl
    have o : x.regs one = 1 := rfl
    have sz : x.regs row = rowSize i t T := rfl
    apply WP.Exact.exec
    wram_exec [beginCode, a, b₀, e, f, z, o, sz, dhFit, hEq, heightFit, shift, spanFit,
      volumeFit, rowEq, rowFit, gFit]
    rfl
  obtain ⟨z, scan, sum, saved⟩ := loop_exec (Nat.two_pow_pos bits)
    (Nat.zero_lt_two.trans v.positions) depth V 0 y rfl rfl rfl rfl rfl rfl rfl
    depthFit volumeFit (by simpa only [Nat.zero_add] using scaleFit)
  have sumAt : z.regs total = mass := (Nat.zero_add mass) ▸ sum
  have keep (a : Fin 19) (ha : 7 ≤ a.val) : z.regs a = y.regs a :=
    scan.regs_eq (Code.preserves_of_preservesAllPred (P := fun a => 7 ≤ a.val) (by decide) a ha)
  have gAt : z.regs guess = g := keep _ (by decide)
  have gu : z.regs raw = guessUnit T := keep _ (by decide)
  have iu : z.regs shapes = indexUnit T := keep _ (by decide)
  have guSize : z.regs grid = (T.grid.resolution + 1) * (T.grid.resolution + 1) :=
    keep _ (by decide)
  obtain ⟨ng, ni⟩ := selection_totals T v r depth n
  have gWords : mass * guessUnit T = guessSize T r depth n := ng.symm
  have iWords : mass * indexUnit T = indexSize T r depth n := ni.symm
  have sFit : Fits w s := room.of_le (Nat.le_add_right ..)
  have pFit : Fits w p := sFit.of_le (sEq ▸ Nat.le_add_right ..)
  have guessFit : Fits w (guessSize T r depth n) := pFit.of_le (Nat.le_add_left ..)
  have indexFit : Fits w (indexSize T r depth n) := sFit.of_le (sEq ▸ Nat.le_add_left ..)
  let last := ((((z.set raw (guessSize T r depth n)).set raw p).set shapes
    (indexSize T r depth n)).set shapes s).set wb endAddr
  have put : Exec w finish z last 5 := by
    apply WP.Exact.exec
    wram_exec [finish, sumAt, gu, iu, guSize, gAt, gWords, iWords, guessFit, indexFit, pFit,
      sFit, room]
    rfl
  have done := beginRun.within.seq (scan.seq put.within)
  exact ⟨last, done.mono (by omega), ⟨keep height (by decide), gAt, rfl, rfl, rfl⟩, saved⟩

private def rootNodes : Code .exact 19 := ram_exact[
  nodes ← rem * laneCount; nodes ← nodes + suffix]

/-- Allocate for the physical butterfly, whose node count equals its input lane count. -/
def rootCode : Code .exact 19 := .seq rootNodes code

/-- The butterfly case takes just the original suffix, depth, and base. Both dimensions of
the root are computed by the program, including its initial position count. -/
theorem root_exec [Field K] [DecidableEq D] (T : BlockTables K D) (v : T.Valid) (i t : Params)
    (b r k : ℕ) (mem : ℕ → ℕ) {w : ℕ} :
    let depth := k + 1
    let h := T.inputLanes r depth
    let g := b + rowSize i t T * depth
    let p := g + guessSize T r depth h
    let s := inputEnd T i t b r depth h
    let endAddr := s + (T.grid.resolution + 1) * (T.grid.resolution + 1)
    Fits w (h * 2 ^ h) → Fits w endAddr →
    ∃ y, ExecWithin w rootCode (initial T i t b r depth 0 mem) y (6 * depth + 15) ∧
      Addresses y h g p s endAddr ∧ y.mem = mem := by
  intro depth h g p s endAddr volFit room
  have hh : 0 < h := by
    change 0 < laneBits T.port (T.inputLanes r k) T.degrees
    rw [degrees_cons v]
    simp only [laneBits]
    omega
  have hFit := volFit.of_le (Nat.le_mul_of_pos_right h (Nat.two_pow_pos h))
  let bits := laneBits T.port 0 T.degrees
  have eq : depth * bits + r = h := (T.inputLanes_eq r depth).symm
  have partFit := hFit.of_le (eq ▸ Nat.le_add_right (depth * bits) r)
  let x := initial T i t b r depth 0 mem
  have prep : Exec w rootNodes x (initial T i t b r depth h mem) 2 := by
    have hd : x.regs rem = depth := rfl
    have hb : x.regs laneCount = bits := rfl
    have hr : x.regs suffix = r := rfl
    apply WP.Exact.exec
    wram_exec [rootNodes, hd, hb, hr, partFit, eq, hFit]
    apply Data.ext
    · funext a
      fin_cases a <;> rfl
    · rfl
  obtain ⟨y, run, addr, frame⟩ := exec T v i t b r depth h hh mem volFit room
  exact ⟨y, (prep.within.seq run).mono (by omega), addr, frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Allocator
