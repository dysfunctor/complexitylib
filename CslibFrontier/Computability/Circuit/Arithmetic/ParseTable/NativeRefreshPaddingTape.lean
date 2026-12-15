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
  have view : u.comap bank = NativeRefreshPadding.initial q.src q.dst q.old q.padded x.mem :=
    Data.ext (funext fun j => (loaded j).trans (hRow j)) uMem
  obtain ⟨p, pad, padded, frame⟩ := NativeRefreshPadding.exec_separated q.src q.dst q.bits q.fits
    x.mem (hOrder.imp_right fun h => Or.inl ((Nat.add_le_add_left q.fits _).trans h))
    hSource hEnd (by fits) hRead
  let z := p.extend bank u
  have paddedRun := ExecWithin.rename inj (view.symm ▸ pad)
  have survives (j : Fin 15) (bound : 11 ≤ j.val) (ne : j ≠ cursor) :
      z.regs j = x.regs j :=
    (Data.extend_regs_of_forall_ne p u j (fun _ => bank_ne _ j bound)).trans
      (keep j ne (fun _ => bank_ne _ j bound))
  have ptr : z.regs cursor = x.regs cursor + 11 :=
    (Data.extend_regs_of_forall_ne p u _ (fun j => bank_ne j cursor (by decide))).trans next
  have hn : z.regs left = x.regs left := survives left (by decide) (by decide)
  have ho : z.regs constOne = 1 := (survives constOne (by decide) (by decide)).trans hOne
  have hz : z.regs constZero = x.regs constZero := survives constZero (by decide) (by decide)
  let y := z.set left (x.regs left - 1)
  have final : ExecWithin w finish z y 1 := by
    apply ExecWithin.op
    rw [Op.eval_exactBin, hn, ho]
    rw [BinOp.evalExact, ite_eq_left (Nat.succ_le_of_lt hPos)]
    exact Data.put_of_fits (by fits)
  refine ⟨y, (load.seq (paddedRun.seq final)).mono (by omega), ?_, ?_, ?_, ?_, padded, frame⟩
  all_goals
    simp only [y, Data.set_regs]
  all_goals update_simp
  all_goals assumption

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
        have pos : 0 < x.regs left := by simp [count]
        have next : (Cond.lt constZero left).Holds x := by simpa [Cond.holds_lt, zero] using pos
        have row (j : Fin 11) : x.mem (x.regs cursor + j.val) = q.words j := by
          rw [ptr]
          exact rows 0 j
        have length := List.length_cons (a := q) (as := xs)
        have room : Fits w (x.regs cursor + 11) := framesFit.of_le (by rw [ptr]; omega)
        have leftFit : Fits w (x.regs left) := framesFit.of_le (by omega)
        obtain ⟨z, visitRun, zCursor, zLeft, zOne, zZero, padded, frame⟩ :=
          step_exec q x row room one leftFit pos sep srcFit dstFit read
        have memory := output_eq q padded frame
        have nextRows (i : Fin xs.length) (j : Fin 11) :
            z.mem (base + 11 + 11 * i.val + j.val) = xs[i.val].words j := by
          have disjoint := apart q List.mem_cons_self
          rw [frame _ (by have := i.isLt; have := j.isLt; omega)]
          simpa only [Fin.val_succ, List.getElem_cons_succ, Nat.mul_succ, Nat.add_assoc,
            Nat.add_left_comm (11 * i.val) 11] using rows i.succ j
        have nextApart (t : Request) (ht : t ∈ xs) :
            base + 11 + 11 * xs.length ≤ t.dst ∨ t.dst + t.padded ≤ base + 11 := by
          have old := apart t (List.mem_cons_of_mem _ ht)
          omega
        obtain ⟨y, rest, final⟩ := ih z (base + 11) (memory.symm ▸ tail)
          ⟨zCursor.trans (by rw [ptr]), by omega, zOne, zZero.trans zero⟩
          (framesFit.of_le (by omega)) nextApart nextRows
        refine ⟨y, (ExecWithin.loop_iter next visitRun rest).mono (by simp [ticks]; omega), ?_⟩
        rw [final, memory, List.foldl_cons]
  exact loop xs (initial frames xs.length mem) frames ready ⟨rfl, rfl, rfl, rfl⟩ hFrames away hRow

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
  generalize hx : initial frames xs.length mem = x
  have regs : x.regs cursor = frames ∧ x.regs left = xs.length ∧
      x.regs constOne = 1 ∧ x.regs constZero = 0 := hx ▸ ⟨rfl, rfl, rfl, rfl⟩
  have hm : mem = x.mem := hx ▸ rfl
  rw [hm] at hRow hRead ⊢
  clear hx hm mem
  induction xs generalizing frames x with
  | nil =>
    have stop : ¬(Cond.lt constZero left).Holds x := by simp [regs.2.1, regs.2.2.2]
    exact ⟨x, ExecWithin.loop_exit stop, by simp, fun _ _ => rfl⟩
  | cons q xs ih =>
    obtain ⟨ptr, count, one, zero⟩ := regs
    simp only [List.length_cons, List.pairwise_cons, List.forall_mem_cons]
      at hPair hFrames hSrc hDst hEnd hRead count ⊢
    have go : (Cond.lt constZero left).Holds x := by simp [zero, count]
    have row (j : Fin 11) : x.mem (x.regs cursor + j.val) = q.words j := by
      rw [ptr]
      exact hRow 0 j
    have bound := hEnd.1
    have cut := hDst.1
    have source := hSrc.1
    obtain ⟨z, visitRun, zCursor, zLeft, zOne, zZero, padded, frame⟩ :=
      step_exec q x row (by fits) one (by fits) (by omega) (Or.inl (hSrc.1.trans cut))
        (by fits) bound hRead.1
    have unchanged (a : ℕ) (ha : a < cutoff) : z.mem a = x.mem a :=
      frame a (Or.inl (ha.trans_le cut))
    have tailRows (i : Fin xs.length) (j : Fin 11) :
        z.mem (frames + 11 + 11 * i.val + j.val) = xs[i.val].words j := by
      rw [unchanged _ (by omega)]
      simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hRow i.succ j
    have tailRead (p : Request) (hp : p ∈ xs) (i : Fin p.old) :
        z.mem (p.src + i.val) = (p.bits i).toNat :=
      (unchanged _ ((Nat.add_lt_add_left i.isLt _).trans_le (hSrc.2 p hp))).trans (hRead.2 p hp i)
    obtain ⟨y, rest, fields, outer⟩ := ih (frames + 11) hPair.2 (by omega)
      hSrc.2 hDst.2 hEnd.2 z tailRead tailRows
      ⟨by omega, by omega, zOne, zZero.trans zero⟩
    refine ⟨y, (ExecWithin.loop_iter go visitRun rest).mono (by
      simp only [ticks, List.map_cons, List.sum_cons]
      omega), ⟨?_, fields⟩, ?_⟩
    · intro j
      exact (outer _ fun t ht => Or.inl
        ((Nat.add_lt_add_left j.isLt _).trans_le (hPair.1 t ht))).trans (padded j)
    · exact fun a outside => (outer a outside.2).trans (frame a outside.1)

end Cslib.RotationMap.NativeRefreshPadding.Tape
