/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRequests
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.RegisterLoad
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Expand compact prepared requests into physical native register rows

Source, destination and the two widths determine the entire register row.
The fixed program computes both endpoints and stores the resulting frame.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativePreparedRequestFrames

open WordRAM
open Cslib.RotationMap.NativeRefreshPadding.Tape

private abbrev input : Fin 11 := 0
private abbrev limit : Fin 11 := 1
private abbrev output : Fin 11 := 2
private abbrev one : Fin 11 := 3
private abbrev zero : Fin 11 := 4
private abbrev src : Fin 11 := 5
private abbrev dst : Fin 11 := 6
private abbrev oldWidth : Fin 11 := 7
private abbrev padWidth : Fin 11 := 8
private abbrev oldEnd : Fin 11 := 9
private abbrev padEnd : Fin 11 := 10

/-- Four numeric request words, in the order read by the frame expander. -/
def compact (q : Request) : Fin 4 → ℕ := ![q.src, q.dst, q.old, q.padded]

private abbrev selected (i : Fin 4) : Fin 11 := ⟨5 + i.val, by have := i.isLt; omega⟩
private def frameRegisters : Fin 11 → Fin 11 :=
  ![src, dst, oldWidth, zero, zero, zero, zero, oldEnd, padEnd, zero, one]

private def push (word : Fin 11) : Code .exact 11 :=
  ram_exact[*output ← word; output ← output + one]

private def store : {k : ℕ} → (Fin k → Fin 11) → Code .exact 11
  | 0, _ => .op (.copy output output)
  | k + 1, reg => .seq (store (fun i : Fin k => reg i.castSucc)) (push (reg (Fin.last k)))

private theorem store_exec {w k base : ℕ} (reg : Fin k → Fin 11) (x : Data 11)
    (other : ∀ i, reg i ≠ output)
    (atBase : x.regs output = base) (unit : x.regs one = 1)
    (room : Fits w (base + k)) :
    ∃ y, ExecWithin w (store reg) x y (2 * k + 1) ∧ y.regs output = base + k ∧
      (∀ j, j ≠ output → y.regs j = x.regs j) ∧
      y.mem = writeWords x.mem base (fun i => x.regs (reg i)) := by
  induction k with
  | zero =>
    exact ⟨x, ExecWithin.copy_self, by simpa only [Nat.add_zero] using atBase,
      fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨z, run, ptr, kept, written⟩ := ih (fun i => reg i.castSucc)
      (fun i => other i.castSucc) (room.of_le (by omega))
    let tag := reg (Fin.last k)
    have value : z.regs tag = x.regs tag := kept tag (other (Fin.last k))
    have zOne : z.regs one = 1 := (kept one (by decide)).trans unit
    let y := (z.write (base + k) (x.regs tag)).set output (base + k + 1)
    have emit : ExecWithin w (push tag) z y 2 := by
      wram_exec [push, ptr, value, zOne, room, y]
    refine ⟨y, (run.seq emit).mono (by omega), rfl, ?_, ?_⟩
    · intro j ne
      simp only [y, Data.set_regs, Function.update_of_ne ne]
      exact kept j ne
    · change Function.update z.mem (base + k) (x.regs tag) = _
      rw [written]
      rfl

private def calculate : Code .exact 11 :=
  ram_exact[oldEnd ← dst + oldWidth; padEnd ← dst + padWidth]

private def visit : Code .exact 11 := .seq (RegisterLoad.code input one selected)
  (.seq calculate (store frameRegisters))

/-- The fixed frame expansion loop uses constant register space. -/
def code : Code .exact 11 := .loop (.lt input limit) visit

/-- Start at the compact rows and the allocated full-frame interval. -/
@[expose] def initial (base frames count : ℕ) (mem : ℕ → ℕ) : Data 11 :=
  ⟨![base, base + 4 * count, frames, 1, 0, 0, 0, 0, 0, 0, 0], mem⟩

private theorem visit_exec {w base out : ℕ} (q : Request) (x : Data 11)
    (atInput : x.regs input = base) (atOutput : x.regs output = out)
    (atOne : x.regs one = 1) (atZero : x.regs zero = 0)
    (read : ∀ i, x.mem (base + i.val) = compact q i)
    (inRoom : Fits w (base + 4)) (outRoom : Fits w (out + 11))
    (destFit : Fits w (q.dst + q.padded)) :
    ∃ y, ExecWithin w visit x y 34 ∧ y.regs input = base + 4 ∧ y.regs output = out + 11 ∧
      y.regs limit = x.regs limit ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
      y.mem = writeWords x.mem out q.words := by
  obtain ⟨a, load, aMem, aInput, field, keep⟩ := RegisterLoad.exec input one selected x
    (by decide) (by decide) (by decide) (by decide) atOne (atInput.symm ▸ inRoom)
  have got (i : Fin 4) : a.regs (selected i) = compact q i := by rw [field, atInput, read]
  have aSrc : a.regs src = q.src := got 0
  have aDst : a.regs dst = q.dst := got 1
  have aOld : a.regs oldWidth = q.old := got 2
  have aPad : a.regs padWidth = q.padded := got 3
  have aOut : a.regs output = out := (keep output (by decide) (by decide)).trans atOutput
  have aOne : a.regs one = 1 := (keep one (by decide) (by decide)).trans atOne
  have aZero : a.regs zero = 0 := (keep zero (by decide) (by decide)).trans atZero
  have oldFits := destFit.of_le (Nat.add_le_add_left q.fits _)
  let b := (a.set oldEnd (q.dst + q.old)).set padEnd (q.dst + q.padded)
  have compute : ExecWithin w calculate a b 2 := by
    wram_exec [calculate, aDst, aOld, aPad, oldFits, destFit, b]
  have keepB (i : Fin 11) (neOld : i ≠ oldEnd) (nePad : i ≠ padEnd) :
      b.regs i = a.regs i := by
    simp only [b, Data.set_regs, Function.update_of_ne neOld, Function.update_of_ne nePad]
  have words : (fun i => b.regs (frameRegisters i)) = q.words := by
    rw [q.words_eq]
    funext i
    fin_cases i <;> first
    | rfl
    | exact (keepB _ (by decide) (by decide)).trans aSrc
    | exact (keepB _ (by decide) (by decide)).trans aDst
    | exact (keepB _ (by decide) (by decide)).trans aOld
    | exact (keepB _ (by decide) (by decide)).trans aZero
    | exact (keepB _ (by decide) (by decide)).trans aOne
  obtain ⟨y, run, yOut, yKeep, memory⟩ := store_exec frameRegisters b (by decide)
    ((keepB output (by decide) (by decide)).trans aOut)
    ((keepB one (by decide) (by decide)).trans aOne) outRoom
  have same (i : Fin 11) (o : i ≠ output) (p : i ≠ oldEnd) (q : i ≠ padEnd) :
      y.regs i = a.regs i := (yKeep i o).trans (keepB i p q)
  refine ⟨y, load.seq (compute.seq run), ?_, yOut, ?_, ?_, ?_, ?_⟩
  · rw [same input (by decide) (by decide) (by decide), aInput, atInput]
  · exact (same limit (by decide) (by decide) (by decide)).trans
      (keep limit (by decide) (by decide))
  · exact (same one (by decide) (by decide) (by decide)).trans aOne
  · exact (same zero (by decide) (by decide) (by decide)).trans aZero
  · rw [memory, words]
    change writeWords a.mem out q.words = _
    rw [aMem]

/-- Construct all actual request frames, with raw words and other regions preserved. -/
theorem exec {w : ℕ} (base frames : ℕ) (xs : List Request) (mem : ℕ → ℕ)
    (before : base + 4 * xs.length ≤ frames) (room : Fits w (frames + 11 * xs.length))
    (inputRows : ∀ (i : Fin xs.length) (j : Fin 4),
      mem (base + 4 * i.val + j.val) = compact xs[i.val] j)
    (destFit : ∀ q ∈ xs, Fits w (q.dst + q.padded)) :
    ∃ y, ExecWithin w code (initial base frames xs.length mem) y (36 * xs.length + 2) ∧
      (∀ (i : Fin xs.length) (j : Fin 11),
        y.mem (frames + 11 * i.val + j.val) = xs[i.val].words j) ∧
      ∀ a, a < frames ∨ frames + 11 * xs.length ≤ a → y.mem a = mem a := by
  let x := initial base frames xs.length mem
  let I (k : ℕ) (z : Data 11) : Prop :=
    z.regs input = base + 4 * k ∧ z.regs output = frames + 11 * k ∧
    z.regs limit = base + 4 * xs.length ∧ z.regs one = 1 ∧ z.regs zero = 0
  have start : I 0 x := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨y, run, _, cells, frame⟩ := ExecWithin.loop_writeWords_state
    (ticks := 34) visit (.lt input limit) x frames mem
    (fun i : Fin xs.length => xs[i.val].words) I start rfl (by
      intro k z hz
      change z.regs input < z.regs limit ↔ k < xs.length
      rw [hz.1, hz.2.2.1]
      omega) (by
      intro i z state frame
      obtain ⟨inCur, outCur, endAt, oneAt, zeroAt⟩ := state
      let k := i.val
      let q := xs[i.val]
      let inBase := base + 4 * k
      have read (j : Fin 4) : z.mem (inBase + j.val) = compact q j := by
        rw [frame _ (Or.inl (by have := j.isLt; dsimp [inBase]; omega))]
        exact inputRows i j
      obtain ⟨y, run, iy, oy, lim, yo, yz, memory⟩ := visit_exec q z inCur outCur oneAt zeroAt read
        (room.of_le (by omega)) (room.of_le (by omega))
        (destFit q (List.getElem_mem _))
      refine ⟨y, run, ⟨?_, ?_, lim.trans endAt, yo, yz⟩, memory⟩
      · rw [iy]
        omega
      · rw [oy]
        omega)
  exact ⟨y, run, cells, frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.NativePreparedRequestFrames
