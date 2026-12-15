/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOccurrenceReplay
public import CslibFrontier.Computability.WordRAM.CopyExact
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Produce the physical register tape for the actual occurrence rows

The source image contains the literal register arguments of every original
row in its finite occurrence order. A single fixed copying program installs
the contiguous tape at its allocated replay destination, paying for every
native word written.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeOccurrenceReplay.Frames

open Cslib.WordRAM

variable {α : Type} {r k : ℕ}

/-- A literal source image of the register arguments of the selected rows. -/
def sourceImage (hr : 0 < r) (words : α → Fin r → ℕ) (rows : List α) (base : ℕ) (mem : ℕ → ℕ)
    (a : ℕ) : ℕ :=
  if a < base then mem a
  else if idx : (a - base) / r < rows.length then
    words rows[(a - base) / r] ⟨(a - base) % r, Nat.mod_lt _ hr⟩
  else mem a

/-- At a physical frame address the source contains the exact register argument. -/
theorem sourceImage_read (hr : 0 < r) (words : α → Fin r → ℕ) (rows : List α)
    (base : ℕ) (mem : ℕ → ℕ)
    (i : Fin rows.length) (j : Fin r) :
    sourceImage hr words rows base mem (base + r * i.val + j.val) = words rows[i.val] j := by
  have rel : base + r * i.val + j.val - base = r * i.val + j.val := by omega
  have div : (r * i.val + j.val) / r = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have mod : (r * i.val + j.val) % r = j.val := by
    rw [Nat.add_comm, Nat.mul_comm r, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  unfold sourceImage
  rw [ite_eq_right (by omega)]
  simp only [rel, div, i.isLt, dite_true, mod]

/-- Preparing the literal source image preserves every address outside the allocated tape. -/
theorem sourceImage_outside (hr : 0 < r) (words : α → Fin r → ℕ) (rows : List α)
    (base : ℕ) (mem : ℕ → ℕ)
    {a : ℕ} (h : a < base ∨ base + r * rows.length ≤ a) :
    sourceImage hr words rows base mem a = mem a := by
  rcases h with below | beyond
  · rw [sourceImage, ite_eq_left below]
  · have noRow : ¬ (a - base) / r < rows.length := by
      rw [Nat.div_lt_iff_lt_mul hr, Nat.mul_comm rows.length]
      omega
    rw [sourceImage, ite_eq_right (by omega), dite_eq_right noRow]

/-- The same fixed exact copy code produces the replay's physical register tape. -/
def code : Code .exact 7 := ArrayCopy.exactProgram

/-- The copy parameters depend only on the register width and row count. -/
def initial (r count src dst : ℕ) (mem : ℕ → ℕ) : Data 7 :=
  ⟨![src, dst, r * count, 0, 0, 0, 0], mem⟩

/-- Copy the actual frames and preserve the source, gathered fields and all other allocations. -/
theorem exec {w : ℕ} (rows : List (Row r k)) (src dst : ℕ) (mem : ℕ → ℕ)
    (hOrder : src + r * rows.length ≤ dst) (hEnd : Fits w (dst + r * rows.length))
    (hOne : Fits w 1)
    (hSource : ∀ (i : Fin rows.length) (j : Fin r),
      mem (src + r * i.val + j.val) = rows[i.val].words j) :
    ∃ y, ExecWithin w code (initial r rows.length src dst mem) y (7 * (r * rows.length) + 4) ∧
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
    have inside : r * i.val + j.val < r * rows.length := by have := j.isLt; omega
    rw [copied, Nat.add_assoc, ArrayCopy.copyPrefix_read inside, ← Nat.add_assoc]
    exact hSource i j
  · intro a outside
    rw [copied, ArrayCopy.copyPrefix_outside (by omega)]

/-- Install the selected rows directly from their literal source image. -/
theorem exec_source {w : ℕ} (hr : 0 < r) (rows : List (Row r k)) (src dst : ℕ) (mem : ℕ → ℕ)
    (hOrder : src + r * rows.length ≤ dst) (hEnd : Fits w (dst + r * rows.length))
    (hOne : Fits w 1) :
    let source := sourceImage hr Row.words rows src mem
    ∃ y, ExecWithin w code (initial r rows.length src dst source) y (7 * (r * rows.length) + 4) ∧
      (∀ (i : Fin rows.length) (j : Fin r),
        y.mem (dst + r * i.val + j.val) = rows[i.val].words j) ∧
      ∀ a, a < dst ∨ dst + r * rows.length ≤ a → y.mem a = source a :=
  exec rows src dst (sourceImage hr Row.words rows src mem) hOrder hEnd hOne
    (sourceImage_read hr Row.words rows src mem)

/-- Sequence two stages in separate register banks with their actual common memory. -/
def append {s : ℕ} (a : Code .exact r) (b : Code .exact s) : Code .exact (r + s) :=
  .seq (a.rename (Fin.castAdd s)) (b.rename (Fin.natAdd r))

/-- Initialize both banks before starting the two physical stages. -/
def start {s : ℕ} (x : Data r) (y : Data s) : Data (r + s) :=
  ⟨Fin.addCases x.regs y.regs, x.mem⟩

/-- Only the registers of the second bank are used at startup. -/
theorem start_congr {s : ℕ} (x : Data r) {y z : Data s} (regs : y.regs = z.regs) :
    start x y = start x z := by
  unfold start
  rw [regs]

/-- Preserve the second bank through the first stage and pass its actual resulting memory. -/
theorem append_exec {s w T U : ℕ} {a : Code .exact r} {b : Code .exact s}
    {x y : Data r} {u v : Data s} (hA : ExecWithin w a x y T) (hB : ExecWithin w b u v U)
    (hMem : u.mem = y.mem) :
    ∃ z, ExecWithin w (append a b) (start x u) z (T + U) ∧
      z.comap (Fin.natAdd r) = v := by
  let p := start x u
  let q := y.extend (Fin.castAdd s) p
  have l : (Fin.castAdd s : Fin r → Fin (r + s)).Injective := Fin.castAdd_injective _ _
  have h : (Fin.natAdd r : Fin s → Fin (r + s)).Injective := Fin.natAdd_injective _ _
  have pView : p.comap (Fin.castAdd s) = x := by
    apply Data.ext
    · funext j
      simp only [p, start, Data.comap_regs, Fin.addCases_left]
    · rfl
  have qView : q.comap (Fin.natAdd r) = u := by
    apply Data.ext
    · funext j
      rw [Data.comap_regs, Data.extend_regs_of_forall_ne y p _]
      · simp only [p, start, Fin.addCases_right]
      · intro i same
        have eq : i.val = r + j.val := congrArg Fin.val same
        have := i.isLt
        omega
    · exact hMem.symm
  exact ⟨v.extend (Fin.natAdd r) q, ((pView.symm ▸ hA).rename l).seq
    ((qView.symm ▸ hB).rename h), Data.comap_extend h _ _⟩

end Cslib.Circuits.Frontier.SixPartyLayout.NativeOccurrenceReplay.Frames
