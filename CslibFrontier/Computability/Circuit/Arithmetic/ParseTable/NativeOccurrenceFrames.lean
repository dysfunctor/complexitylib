/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOccurrenceReplay
public import CslibFrontier.Computability.WordRAM.CopyExact

/-!
# Produce the physical register tape for the actual occurrence rows

The source image contains the literal register arguments of every original
row in its finite occurrence order. A single fixed copying program installs
the contiguous tape at its allocated replay destination, paying for every
native word written.

## Main results

* `sourceImage`, `sourceImage_read`, `sourceImage_outside`: the literal source tape, its frame
  words and the memory it leaves unchanged.
* `exec`: `ArrayCopy.exactProgram` copies the source tape to the replay destination.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeOccurrenceReplay.Frames

open Cslib.WordRAM

variable {α : Type*} {r k : ℕ}

/-- A literal source image of the register arguments of the selected rows. -/
def sourceImage (words : α → Fin r → ℕ) (rows : List α) (base : ℕ) (mem : ℕ → ℕ)
    (a : ℕ) : ℕ :=
  if h : base ≤ a ∧ a < base + r * rows.length then
    have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have idx : (a - base) / r < rows.length := by
      rw [Nat.div_lt_iff_lt_mul hr, Nat.mul_comm]
      omega
    words rows[(a - base) / r] ⟨(a - base) % r, Nat.mod_lt _ hr⟩
  else mem a

/-- At a physical frame address the source contains the exact register argument. -/
theorem sourceImage_read (words : α → Fin r → ℕ) (rows : List α) (base : ℕ) (mem : ℕ → ℕ)
    (i : Fin rows.length) (j : Fin r) :
    sourceImage words rows base mem (base + r * i.val + j.val) = words rows[i.val] j := by
  have rel : base + r * i.val + j.val - base = r * i.val + j.val := by omega
  have div : (r * i.val + j.val) / r = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ j.pos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have mod : (r * i.val + j.val) % r = j.val := by
    rw [Nat.add_comm, Nat.mul_comm r, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have width : r * i.val + r ≤ r * rows.length := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ i.isLt
  have inside : base ≤ base + r * i.val + j.val ∧
      base + r * i.val + j.val < base + r * rows.length := by
    have := j.isLt
    omega
  rw [sourceImage, dite_eq_left inside]
  simp only [rel, div, mod]

/-- Preparing the literal source image preserves every address outside the allocated tape. -/
theorem sourceImage_outside (words : α → Fin r → ℕ) (rows : List α) (base : ℕ) (mem : ℕ → ℕ)
    {a : ℕ} (h : a < base ∨ base + r * rows.length ≤ a) :
    sourceImage words rows base mem a = mem a := by
  rw [sourceImage, dite_eq_right (by omega)]

/-- The copy parameters depend only on the register width and row count. -/
def initial (r count src dst : ℕ) (mem : ℕ → ℕ) : Data 7 :=
  ⟨![src, dst, r * count, 0, 0, 0, 0], mem⟩

/-- Copy the actual frames and preserve the source, gathered fields and all other allocations. -/
theorem exec {w : ℕ} (rows : List (Row r k)) (src dst : ℕ) (mem : ℕ → ℕ)
    (hOrder : src + r * rows.length ≤ dst) (hEnd : Fits w (dst + r * rows.length))
    (hOne : Fits w 1)
    (hSource : ∀ (i : Fin rows.length) (j : Fin r),
      mem (src + r * i.val + j.val) = rows[i.val].words j) :
    ∃ y, ExecWithin w ArrayCopy.exactProgram (initial r rows.length src dst mem) y
        (7 * (r * rows.length) + 4) ∧
      (∀ (i : Fin rows.length) (j : Fin r),
        y.mem (dst + r * i.val + j.val) = rows[i.val].words j) ∧
      ∀ a, a < dst ∨ dst + r * rows.length ≤ a → y.mem a = mem a := by
  obtain ⟨y, run, copied, _⟩ := ArrayCopy.exec_exact_with_registers
    (initial r rows.length src dst mem)
    hOne (hEnd.of_le (show src + r * rows.length ≤ dst + r * rows.length by omega))
    hEnd (.inl hOrder)
  change y.mem = ArrayCopy.copyPrefix mem src dst (r * rows.length) at copied
  refine ⟨y, run, ?_, ?_⟩
  · intro i j
    have width : r * i.val + r ≤ r * rows.length := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ i.isLt
    have inside : r * i.val + j.val < r * rows.length := by
      have := j.isLt
      omega
    rw [copied, Nat.add_assoc, ArrayCopy.copyPrefix_read inside, ← Nat.add_assoc]
    exact hSource i j
  · intro a outside
    rw [copied, ArrayCopy.copyPrefix_outside (by omega)]

end Cslib.Circuits.Frontier.SixPartyLayout.NativeOccurrenceReplay.Frames
