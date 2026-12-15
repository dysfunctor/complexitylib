/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshPaddingTape
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshPaddingTape

/-!
# Execute prepared field writes on evolving source memory

A fixed padding loop handles ordinary copies as requests with equal widths.
Requests read the current memory, so a later field may use an earlier prepared
field. The register rows survive every request.
-/

public section

namespace Cslib.RotationMap.NativeRefreshPadding.Tape

open Cslib.WordRAM

/-- The specified effect of one field request at its actual destination. -/
def Request.outputMemory (q : Request) (mem : ℕ → ℕ) (a : ℕ) : ℕ :=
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

/-- The current request writes the specified padded bit at its physical address. -/
theorem Request.outputMemory_at (q : Request) (mem : ℕ → ℕ) (i : Fin q.padded) :
    q.outputMemory mem (q.dst + i.val) =
      (BitString.zeroExtend (d' := q.padded) q.bits i).toNat := by
  have owns := And.intro (Nat.le_add_right q.dst i.val) (Nat.add_lt_add_left i.isLt q.dst)
  unfold Request.outputMemory
  rw [dite_eq_left owns]
  exact congrArg (fun j => (BitString.zeroExtend (d' := q.padded) q.bits j).toNat)
    (Fin.ext (by dsimp; omega))

/-- Every address excluded from the request intervals keeps its initial value. -/
theorem fold_frame (xs : List Request) (mem : ℕ → ℕ) (a : ℕ)
    (outside : ∀ q ∈ xs, a < q.dst ∨ q.dst + q.padded ≤ a) :
    xs.foldl (fun mem q => q.outputMemory mem) mem a = mem a := by
  induction xs generalizing mem with
  | nil => rfl
  | cons q xs ih =>
    rw [List.foldl_cons, ih _ (fun q h => outside q (List.mem_cons_of_mem _ h))]
    exact q.outputMemory_outside mem (outside q List.mem_cons_self)

/-- A request's written cells persist when all destination intervals are pairwise disjoint. -/
theorem fold_reads (xs : List Request) (mem : ℕ → ℕ)
    (apart : xs.Pairwise (fun q t => q.dst + q.padded ≤ t.dst ∨ t.dst + t.padded ≤ q.dst))
    (q : Request) (member : q ∈ xs) (i : Fin q.padded) :
    xs.foldl (fun mem q => q.outputMemory mem) mem (q.dst + i.val) =
      (BitString.zeroExtend (d' := q.padded) q.bits i).toNat := by
  induction xs generalizing mem with
  | nil => exact (List.not_mem_nil member).elim
  | cons t xs ih =>
    obtain ⟨outside, tail⟩ := List.pairwise_cons.mp apart
    rw [List.foldl_cons]
    rcases List.mem_cons.mp member with eq | member
    · subst t
      have other (t : Request) (ht : t ∈ xs) :
          q.dst + i.val < t.dst ∨ t.dst + t.padded ≤ q.dst + i.val := by
        have disjoint := outside t ht
        have bound := i.isLt
        omega
      exact (fold_frame xs _ _ other).trans (q.outputMemory_at mem i)
    · exact ih _ tail member

end Cslib.RotationMap.NativeRefreshPadding.Tape
