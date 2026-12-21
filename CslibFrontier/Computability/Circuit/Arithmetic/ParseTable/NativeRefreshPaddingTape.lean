/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshPadding
import CslibFrontier.Computability.WordRAM.RegisterLoad
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Pad every demanded tie word on one physical tape

A fixed native loop loads the register image of the next zero-extension job.
A request may read a field that an earlier request prepared. When all source
fields stay below a fixed cutoff, increasing disjoint destinations preserve all
writes as well as the original sources.

## Main definitions

* `Request.words` gives the eleven register values stored for a `Request`.
* `Ready` checks each source against the memory left by the preceding writes.
* `initial` sets up the loop `code` to visit the tape in `ticks` steps or fewer.

## Main results

* `exec_current` computes the final memory by folding the request updates.
* `exec` proves zero extension and preservation outside the destination intervals.
* `ticks_le` bounds the cost in terms of the number and maximum width of the requests.
-/

public section

namespace Cslib.RotationMap.NativeRefreshPadding.Tape

open Cslib.WordRAM

/-- One actual padded demand field, with its gathered source and allocated destination. -/
structure Request where
  /-- Address of the actual gathered source word. -/
  src : ℕ
  /-- Address of the complete padded destination. -/
  dst : ℕ
  /-- Width of the original field. -/
  old : ℕ
  /-- Width of the padded field. -/
  padded : ℕ
  /-- The original field fits the allocated destination. -/
  fits : old ≤ padded
  /-- The original field at the typed record address. -/
  bits : BitString old

/-- The literal register frame of one request. -/
@[expose] def Request.words (q : Request) : Fin 11 → ℕ :=
  (NativeRefreshPadding.initial q.src q.dst q.old q.padded (fun _ => 0)).regs

/-- Each job charges the native copy/clear, frame load, decrement and loop control. -/
@[expose] def ticks (xs : List Request) : ℕ :=
  (xs.map fun q => 7 * q.old + 4 * (q.padded - q.old) + 32).sum + 2

/-- Each padding visit costs at most seven ticks per padded bit and fixed overhead. -/
theorem ticks_le (xs : List Request) (width : ℕ) (hWidth : ∀ q ∈ xs, q.padded ≤ width) :
    ticks xs ≤ (7 * width + 32) * xs.length + 2 := by
  unfold ticks
  rw [Nat.mul_comm _ xs.length]
  apply Nat.add_le_add_right
  apply List.sum_map_le_length_mul
  intro q hq
  have := hWidth q hq
  have := q.fits
  omega

private abbrev bank : Fin 11 → Fin 15 := Fin.castAdd 4
private abbrev cursor : Fin 15 := 11
private abbrev left : Fin 15 := 12
private abbrev constOne : Fin 15 := 13
private abbrev constZero : Fin 15 := 14

private def finish : Code .exact 15 := .op (.exactBin .sub left left constOne)
private def visit : Code .exact 15 :=
  .seq (RegisterLoad.code cursor constOne bank)
    (.seq (NativeRefreshPadding.code.rename bank) finish)

/-- One fixed padding loop, including when no tie words need a copy. -/
def code : Code .exact 15 := .loop (.lt constZero left) visit

/-- The padding loop starts at its first literal register row. -/
@[expose] def initial (frames count : ℕ) (mem : ℕ → ℕ) : Data 15 :=
  ⟨fun i => Fin.addCases (fun _ : Fin 11 => 0) ![frames, count, 1, 0] i, mem⟩

private theorem bank_ne (i : Fin 11) (j : Fin 15) (above : 11 ≤ j.val) : bank i ≠ j :=
  Fin.ne_of_val_ne (Nat.ne_of_lt (i.isLt.trans_le above))

private theorem step_exec {w : ℕ} (q : Request) (x : Data 15)
    (hRow : ∀ j : Fin 11, x.mem (x.regs cursor + j.val) = q.words j)
    (hRoom : Fits w (x.regs cursor + 11)) (hOne : x.regs constOne = 1)
    (hLeft : Fits w (x.regs left)) (hPos : 0 < x.regs left)
    (hOrder : q.src + q.old ≤ q.dst ∨ q.dst + q.padded ≤ q.src)
    (hSource : Fits w (q.src + q.old)) (hEnd : Fits w (q.dst + q.padded))
    (hRead : ∀ i : Fin q.old, x.mem (q.src + i.val) = (q.bits i).toNat) :
    ∃ y, ExecWithin w visit x y (7 * q.old + 4 * (q.padded - q.old) + 30) ∧
      y.regs cursor = x.regs cursor + 11 ∧ y.regs left = x.regs left - 1 ∧
      y.regs constOne = 1 ∧ y.regs constZero = x.regs constZero ∧
      (∀ j : Fin q.padded, y.mem (q.dst + j.val) = (BitString.zeroExtend q.bits j).toNat) ∧
      ∀ a, a < q.dst ∨ q.dst + q.padded ≤ a → y.mem a = x.mem a := by
  let inj := Fin.castAdd_injective 11 4
  obtain ⟨u, load, uMem, next, loaded, keep⟩ := RegisterLoad.exec cursor constOne bank x inj
    (fun j => bank_ne j cursor (by decide)) (fun j => bank_ne j constOne (by decide))
    (by decide) hOne hRoom
  obtain ⟨p, pad, padded, frame⟩ := NativeRefreshPadding.exec_separated q.src q.dst q.bits q.fits
    x.mem (hOrder.imp_right fun h => Or.inl ((Nat.add_le_add_left q.fits _).trans h))
    hSource hEnd (by fits) hRead
  let z := p.extend bank u
  have view : u.comap bank = NativeRefreshPadding.initial q.src q.dst q.old q.padded x.mem :=
    Data.ext (funext fun j => (loaded j).trans (hRow j)) uMem
  have paddedRun := ExecWithin.rename inj (view.symm ▸ pad)
  have zReg (j : Fin 15) (bound : 11 ≤ j.val) : z.regs j = u.regs j :=
    Data.extend_regs_of_forall_ne p u j fun _ => bank_ne _ j bound
  have survives (j : Fin 15) (bound : 11 ≤ j.val) (ne : j ≠ cursor) : z.regs j = x.regs j :=
    (zReg j bound).trans (keep j ne fun _ => bank_ne _ j bound)
  let y := z.set left (x.regs left - 1)
  have final : ExecWithin w finish z y 1 :=
    ExecWithin.op (by
      rw [Op.eval_exactBin, survives left (by decide) (by decide),
        (survives constOne (by decide) (by decide)).trans hOne, BinOp.evalExact,
        ite_eq_left (Nat.succ_le_of_lt hPos)]
      exact Data.put_of_fits (by fits))
  refine ⟨y, (load.seq (paddedRun.seq final)).mono (by omega), ?_, ?_, ?_, ?_, padded, frame⟩
  · have := (zReg cursor (by decide)).trans next
    simp only [y, Data.set_regs]
    update_simp
    assumption
  · simp only [y, Data.set_regs]
    update_simp
  · have := (survives constOne (by decide) (by decide)).trans hOne
    simp only [y, Data.set_regs]
    update_simp
    assumption
  · have := survives constZero (by decide) (by decide)
    simp only [y, Data.set_regs]
    update_simp
    assumption

/-- The specified effect of one field request at its actual destination. -/
@[expose] def Request.outputMemory (q : Request) (mem : ℕ → ℕ) (a : ℕ) : ℕ :=
  if h : q.dst ≤ a ∧ a < q.dst + q.padded then
    (BitString.zeroExtend (d' := q.padded) q.bits ⟨a - q.dst, by omega⟩).toNat
  else mem a

/-- Writes outside the field interval do not change the current tape. -/
theorem Request.outputMemory_outside (q : Request) (mem : ℕ → ℕ) {a : ℕ}
    (outside : a < q.dst ∨ q.dst + q.padded ≤ a) : q.outputMemory mem a = mem a := by
  unfold Request.outputMemory
  rw [dite_eq_right (by omega : ¬ (q.dst ≤ a ∧ a < q.dst + q.padded))]

/-- Each request reads the correct word after all preceding requests have executed. -/
inductive Ready (w : ℕ) : List Request → (ℕ → ℕ) → Prop
  | nil (mem : ℕ → ℕ) : Ready w [] mem
  | cons (q : Request) (xs : List Request) (mem : ℕ → ℕ)
      (apart : q.src + q.old ≤ q.dst ∨ q.dst + q.padded ≤ q.src)
      (sourceFit : Fits w (q.src + q.old)) (destFit : Fits w (q.dst + q.padded))
      (read : ∀ i : Fin q.old, mem (q.src + i.val) = (q.bits i).toNat)
      (tail : Ready w xs (q.outputMemory mem)) : Ready w (q :: xs) mem

private theorem output_eq (q : Request) {mem next : ℕ → ℕ}
    (writes : ∀ i : Fin q.padded, next (q.dst + i.val) =
      (BitString.zeroExtend (d' := q.padded) q.bits i).toNat)
    (frame : ∀ a, a < q.dst ∨ q.dst + q.padded ≤ a → next a = mem a) :
    next = q.outputMemory mem := by
  funext a
  by_cases owns : q.dst ≤ a ∧ a < q.dst + q.padded
  · rw [Request.outputMemory, dite_eq_left owns]
    have read := writes ⟨a - q.dst, by omega⟩
    simpa only [Nat.add_sub_of_le owns.1] using read
  · have outside : a < q.dst ∨ q.dst + q.padded ≤ a := by omega
    exact (frame a outside).trans (q.outputMemory_outside mem outside).symm

/-- Execute the exact register rows on the same memory, retaining all completed writes. -/
theorem exec_current {w : ℕ} (frames : ℕ) (xs : List Request) (mem : ℕ → ℕ)
    (ready : Ready w xs mem)
    (hFrames : Fits w (frames + 11 * xs.length))
    (away : ∀ q ∈ xs, frames + 11 * xs.length ≤ q.dst ∨ q.dst + q.padded ≤ frames)
    (hRow : ∀ (i : Fin xs.length) (j : Fin 11),
      mem (frames + 11 * i.val + j.val) = xs[i.val].words j) :
    ∃ y, ExecWithin w code (initial frames xs.length mem) y (ticks xs) ∧
      y.mem = xs.foldl (fun mem q => q.outputMemory mem) mem := by
  have loop (xs : List Request) (x : Data 15) (base : ℕ)
      (ready : Ready w xs x.mem)
      (registers : x.regs cursor = base ∧ x.regs left = xs.length ∧
        x.regs constOne = 1 ∧ x.regs constZero = 0)
      (framesFit : Fits w (base + 11 * xs.length))
      (apart : ∀ q ∈ xs, base + 11 * xs.length ≤ q.dst ∨ q.dst + q.padded ≤ base)
      (rows : ∀ (i : Fin xs.length) (j : Fin 11),
        x.mem (base + 11 * i.val + j.val) = xs[i.val].words j) :
      ∃ y, ExecWithin w code x y (ticks xs) ∧
        y.mem = xs.foldl (fun mem q => q.outputMemory mem) x.mem := by
    induction xs generalizing x base with
    | nil =>
      obtain ⟨_, count, _, zero⟩ := registers
      have stopped : ¬(Cond.lt constZero left).Holds x := by
        simp [Cond.holds_lt, count, zero]
      exact ⟨x, ExecWithin.loop_exit stopped, rfl⟩
    | cons q xs ih =>
      obtain ⟨ptr, count, one, zero⟩ := registers
      cases ready with
      | cons _ _ _ sep srcFit dstFit read tail =>
        have next : (Cond.lt constZero left).Holds x := by simp [Cond.holds_lt, zero, count]
        have hlen := List.length_cons (a := q) (as := xs)
        obtain ⟨z, visitRun, zCursor, zLeft, zOne, zZero, padded, frame⟩ :=
          step_exec q x (fun j => ptr ▸ rows 0 j)
            (framesFit.of_le (by omega)) one
            (framesFit.of_le (by omega)) (by omega) sep srcFit dstFit read
        have memory := output_eq q padded frame
        obtain ⟨y, rest, final⟩ := ih z (base + 11) (memory.symm ▸ tail)
          ⟨zCursor.trans (congrArg (· + 11) ptr), by omega, zOne, zZero.trans zero⟩
          (framesFit.of_le (by omega))
          (fun t ht => by
            have := apart t (List.mem_cons_of_mem _ ht)
            omega)
          (fun i j => by
            have := apart q List.mem_cons_self
            have hi := i.isLt
            have hj := j.isLt
            rw [frame _ (by omega)]
            simpa only [Fin.val_succ, List.getElem_cons_succ, Nat.mul_succ, Nat.add_assoc,
              Nat.add_left_comm (11 * i.val) 11] using rows i.succ j)
        exact ⟨y, (ExecWithin.loop_iter next visitRun rest).mono (by
            simp only [ticks, List.map_cons, List.sum_cons]
            omega),
          by rw [final, memory, List.foldl_cons]⟩
  exact loop xs (initial frames xs.length mem) frames ready ⟨rfl, rfl, rfl, rfl⟩ hFrames away hRow

private theorem ready_and_foldl {w : ℕ} (cutoff : ℕ) :
    ∀ (xs : List Request) (mem : ℕ → ℕ),
      xs.Pairwise (fun a b => a.dst + a.padded ≤ b.dst) →
      (∀ q ∈ xs, q.src + q.old ≤ cutoff) → (∀ q ∈ xs, cutoff ≤ q.dst) →
      (∀ q ∈ xs, Fits w (q.dst + q.padded)) →
      (∀ q ∈ xs, ∀ i : Fin q.old, mem (q.src + i.val) = (q.bits i).toNat) →
      Ready w xs mem ∧
        let out := xs.foldl (fun mem q => q.outputMemory mem) mem
        (∀ q ∈ xs, ∀ j : Fin q.padded,
          out (q.dst + j.val) = (BitString.zeroExtend q.bits j).toNat) ∧
        ∀ a, (∀ q ∈ xs, a < q.dst ∨ q.dst + q.padded ≤ a) → out a = mem a
  | [], _, _, _, _, _, _ => ⟨.nil _, by simp, fun _ _ => rfl⟩
  | q :: xs, mem, hPair, hSrc, hDst, hEnd, hRead => by
    simp only [List.pairwise_cons, List.forall_mem_cons] at hPair hSrc hDst hEnd hRead ⊢
    obtain ⟨hReady, hFields, hOuter⟩ := ready_and_foldl cutoff xs (q.outputMemory mem) hPair.2
      hSrc.2 hDst.2 hEnd.2 fun p hp i =>
        (q.outputMemory_outside mem (.inl ((Nat.add_lt_add_left i.isLt _).trans_le
          ((hSrc.2 p hp).trans hDst.1)))).trans (hRead.2 p hp i)
    refine ⟨.cons q xs mem (.inl (hSrc.1.trans hDst.1))
      (hEnd.1.of_le ((hSrc.1.trans hDst.1).trans (Nat.le_add_right ..))) hEnd.1 hRead.1 hReady,
      ⟨fun j => (hOuter _ fun t ht =>
          .inl ((Nat.add_lt_add_left j.isLt _).trans_le (hPair.1 t ht))).trans (by
            simp [Request.outputMemory, j.isLt]), hFields⟩,
      fun a hOut => (hOuter a hOut.2).trans (q.outputMemory_outside mem hOut.1)⟩

/-- Padding zero-extends each requested field and preserves every cell outside the
destination intervals. -/
theorem exec {w : ℕ} (frames cutoff : ℕ) (xs : List Request) (mem : ℕ → ℕ)
    (hPair : xs.Pairwise (fun a b => a.dst + a.padded ≤ b.dst))
    (hFrames : frames + 11 * xs.length ≤ cutoff)
    (hSrc : ∀ q ∈ xs, q.src + q.old ≤ cutoff) (hDst : ∀ q ∈ xs, cutoff ≤ q.dst)
    (hEnd : ∀ q ∈ xs, Fits w (q.dst + q.padded))
    (hRow : ∀ (i : Fin xs.length) (j : Fin 11),
      mem (frames + 11 * i.val + j.val) = xs[i.val].words j)
    (hRead : ∀ q ∈ xs, ∀ i : Fin q.old, mem (q.src + i.val) = (q.bits i).toNat) :
    ∃ y, ExecWithin w code (initial frames xs.length mem) y (ticks xs) ∧
      (∀ q ∈ xs, ∀ j : Fin q.padded,
        y.mem (q.dst + j.val) = (BitString.zeroExtend q.bits j).toNat) ∧
      ∀ a, (∀ q ∈ xs, a < q.dst ∨ q.dst + q.padded ≤ a) → y.mem a = mem a := by
  cases xs with
  | nil =>
    exact ⟨_, ExecWithin.loop_exit (show ¬(0 < 0) by decide), by simp, fun _ _ => rfl⟩
  | cons q xs =>
    obtain ⟨hReady, hFields, hOuter⟩ := ready_and_foldl cutoff (q :: xs) mem hPair hSrc hDst hEnd
      hRead
    have hCut : Fits w cutoff := (hEnd q List.mem_cons_self).of_le
      ((hDst q List.mem_cons_self).trans (Nat.le_add_right ..))
    obtain ⟨y, hy, hmem⟩ := exec_current frames (q :: xs) mem hReady (hCut.of_le hFrames)
      (fun p hp => .inl (hFrames.trans (hDst p hp))) hRow
    exact ⟨y, hy, hmem ▸ hFields, hmem ▸ hOuter⟩

end Cslib.RotationMap.NativeRefreshPadding.Tape
