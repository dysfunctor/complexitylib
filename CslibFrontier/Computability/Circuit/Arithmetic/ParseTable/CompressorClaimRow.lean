/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorClaimWords
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-! # Read one compressor claim from the original public table -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorClaimRow

open WordRAM CompressorClaims

private abbrev source : Fin 9 := 0
private abbrev target : Fin 9 := 1
private abbrev length : Fin 9 := 2
private abbrev stride : Fin 9 := 3
private abbrev job : Fin 9 := 4
private abbrev index : Fin 9 := 5
private abbrev addr : Fin 9 := 6
private abbrev value : Fin 9 := 7
private abbrev one : Fin 9 := 8

private def body : Code .exact 9 := ram_exact[
  addr ← index * stride; addr ← source + addr; addr ← addr + job; value ← *addr;
  addr ← target + index; *addr ← value; index ← index + one ]

/-- Gather one job's exponents in the original scalar order. -/
def code : Code .exact 9 := ram_exact[
  index ← #0; one ← #1; while index < length do [ ⟪body⟫ ] ]

/-- The table base, destination, scalar count, job count and selected job number. -/
def initial (raw dst k jobs j : ℕ) (mem : ℕ → ℕ) : Data 9 :=
  ⟨![raw, dst, k, jobs, j, 0, 0, 0, 0], mem⟩

private def copied (mem : ℕ → ℕ) (raw dst jobs j n : ℕ) : ℕ → ℕ :=
  fun a => if dst ≤ a ∧ a < dst + n then mem (raw + (a - dst) * jobs + j) else mem a

private theorem copied_zero (mem : ℕ → ℕ) (raw dst jobs j : ℕ) :
    copied mem raw dst jobs j 0 = mem := by
  funext a
  simp [copied]

private theorem copied_read {mem : ℕ → ℕ} {raw dst jobs j n i : ℕ} (hi : i < n) :
    copied mem raw dst jobs j n (dst + i) = mem (raw + i * jobs + j) := by
  simp [copied, hi]

private theorem copied_outside {mem : ℕ → ℕ} {raw dst jobs j n a : ℕ}
    (h : a < dst ∨ dst + n ≤ a) : copied mem raw dst jobs j n a = mem a := by
  simp only [copied, ite_eq_right_iff]
  omega

private theorem copied_succ (mem : ℕ → ℕ) (raw dst jobs j n : ℕ) :
    copied mem raw dst jobs j (n + 1) =
      Function.update (copied mem raw dst jobs j n) (dst + n) (mem (raw + n * jobs + j)) := by
  funext a
  by_cases h : a = dst + n
  · subst a
    simp only [Function.update_self, copied_read (Nat.lt_succ_self n)]
  · rw [Function.update_of_ne h]
    simp only [copied, show (dst ≤ a ∧ a < dst + (n + 1)) ↔
      (dst ≤ a ∧ a < dst + n) by omega]

/-- The fixed native pass reads the strided public words and leaves all memory outside
the dense destination intact. The source may lie on either side of the destination. -/
theorem exec {w k jobs : ℕ} (raw dst : ℕ) (j : Fin jobs) (mem : ℕ → ℕ)
    (hOne : Fits w 1) (hSrc : Fits w (raw + k * jobs)) (hDst : Fits w (dst + k))
    (hSep : raw + k * jobs ≤ dst ∨ dst + k ≤ raw)
    (hMem : ∀ a, Fits w (mem a)) :
    ∃ y, ExecWithin w code (initial raw dst k jobs j.val mem) y (9 * k + 4) ∧
      (∀ i : Fin k, y.mem (dst + i.val) = mem (raw + i.val * jobs + j.val)) ∧
      (∀ a, a < dst ∨ dst + k ≤ a → y.mem a = mem a) := by
  have hJob := j.isLt
  let P (i : ℕ) (y : Data 9) : Prop :=
    y.regs source = raw ∧ y.regs target = dst ∧ y.regs length = k ∧
    y.regs stride = jobs ∧ y.regs job = j.val ∧ y.regs one = 1 ∧
    y.mem = copied mem raw dst jobs j.val i
  wram_exec [code]
  refine WP.of_spec (ExecWithin.loop_count (N := k) (T := 7) P
    (fun _ h => h.2.2.1) ?_ ?_ ?_) ?_
  · rintro y ⟨hs, hd, hl, hstride, hj, h1, hm⟩ hi
    let i := y.regs index
    have hb := Nat.mul_le_mul_right jobs (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hb
    have ha : raw + i * jobs + j.val < raw + k * jobs := by
      dsimp only [i]
      omega
    have hread : y.mem (raw + i * jobs + j.val) = mem (raw + i * jobs + j.val) := by
      rw [hm]
      apply copied_outside
      dsimp only [i]
      rcases hSep with h | h <;> omega
    have hprod : Fits w (i * jobs) := hSrc.of_le (by omega)
    have hmid : Fits w (raw + i * jobs) := hSrc.of_le (by omega)
    have haddr := hSrc.of_le ha.le
    have hdest : Fits w (dst + i) := hDst.of_le (by dsimp only [i]; omega)
    have hindex : Fits w (i + 1) := hDst.of_le (by dsimp only [i]; omega)
    have hVal := hMem (raw + i * jobs + j.val)
    wram_exec [body, hs, hd, hstride, hj, h1, hread, hprod, hmid, haddr, hdest, hindex, hVal, i]
    dsimp only [P]
    wram_simp [hs, hd, hl, hstride, hj, h1, hm, ← copied_succ]
  · wram_simp [initial, index, Nat.zero_le]
  · dsimp only [P]
    wram_simp [initial, source, target, length, stride, job, one, copied_zero]
    exact ⟨rfl, rfl, rfl⟩
  · rintro y ⟨⟨_, _, _, _, _, _, hy⟩, _⟩
    refine ⟨by wram_simp; omega, fun i => ?_, fun a ha => ?_⟩
    · rw [hy, copied_read i.isLt]
    · rw [hy, copied_outside ha]

/-- Read the claim selected by an accepted packed draw, even after earlier instructions
that preserve only the original table interval. -/
theorem exec_drawn {w k jobs bits : ℕ} (raw dst : ℕ) (j : Fin jobs) (hw : bits ≤ w)
    (chosen : {xs : Words k jobs w // Admitted bits xs}) (before mem : ℕ → ℕ)
    (hOne : Fits w 1) (hSrc : Fits w (raw + k * jobs)) (hDst : Fits w (dst + k))
    (hSep : raw + k * jobs ≤ dst ∨ dst + k ≤ raw) (hMem : ∀ a, Fits w (mem a))
    (hKeep : ∀ a < k * jobs, mem (raw + a) =
      WordRAM.GuessFrame.PackedWords.install before raw chosen.val (raw + a)) :
    ∃ y, ExecWithin w code (initial raw dst k jobs j.val mem) y (9 * k + 4) ∧
      (∀ i : Fin k, y.mem (dst + i.val) = (claimEquiv k jobs w bits hw chosen j i).val) ∧
      (∀ a, a < dst ∨ dst + k ≤ a → y.mem a = mem a) := by
  obtain ⟨y, hy, hRead, hFrame⟩ := exec raw dst j mem hOne hSrc hDst hSep hMem
  refine ⟨y, hy, fun i => ?_, hFrame⟩
  have hb := Nat.mul_le_mul_right jobs (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hb
  have hj := j.isLt
  rw [hRead, Nat.add_assoc, hKeep _ (by omega), ← Nat.add_assoc]
  exact install_claim hw chosen before raw i j

end Cslib.Circuits.Arithmetic.ParseTable.CompressorClaimRow
