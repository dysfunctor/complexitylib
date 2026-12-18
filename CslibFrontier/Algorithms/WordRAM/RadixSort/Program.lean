/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.RadixSort.Scan
public import CslibFrontier.Computability.WordRAM.Compile

import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Fixed-code native unsigned radix sorter

Two stable scans per bit partition the source into zeros followed by ones in scratch. Swapping
the pointers avoids a copy-back scan. Code and registers are independent of length and key width.
The source pointer on exit identifies the sorted array; the other block is scratch.

## Main definitions

* `pass`: two digit scans and pointer swap.
* `code`: the complete radix sorter with a register-supplied bit bound.
* `timeBound`: explicit instruction bound, excluding halt.

## Main results

* `exec`: complete charged sorting, with permutation, sortedness and a two-array frame.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.RadixSort

open Cslib.WordRAM

/-- Exchange source and scratch, then advance to the next bit. -/
def advance : Code .standard 16 := ram[
  swap ← src; src ← dst; dst ← swap; bit ← bit + one ]

/-- Exactly two stable scans per bit. -/
def pass : Code .standard 16 :=
  .seq (ram[ out ← #0; tag ← #0 ])
    (ram[ ⟪Scan.code⟫; tag ← #1; ⟪Scan.code⟫; ⟪advance⟫ ])

/-- Complete unsigned radix sorter. Parameters are length, two disjoint array bases, and bits.
The returned source register identifies the sorted block. -/
def code : Code .standard 16 :=
  .seq (ram[ one ← #1; two ← #2; bit ← #0 ]) (.loop (.lt bit bits) pass)

/-- All instructions of radix sorting, excluding a final halt. -/
def timeBound (n keyBits : ℕ) : ℕ := keyBits * (22 * n + 15) + 5

private theorem pass_exec {w b s d : ℕ} (xs : List ℕ) (x : Data 16)
    (hn : x.regs len = xs.length) (hs : x.regs src = s) (hd : x.regs dst = d)
    (hb : x.regs bit = b) (ho : x.regs one = 1) (h2 : x.regs two = 2)
    (hmem : Block.HoldsList s xs x.mem) (hwords : ∀ v ∈ xs, Fits w v)
    (hdisj : s + xs.length ≤ d ∨ d + xs.length ≤ s)
    (hsfit : Fits w (s + xs.length)) (hdfit : Fits w (d + xs.length))
    (hbit : Fits w (b + 1)) (h2fit : Fits w 2) :
    ∃ y, ExecWithin w pass x y (22 * xs.length + 13) ∧
      Block.HoldsList d (partition b xs) y.mem ∧
      y.regs src = d ∧ y.regs dst = s ∧ y.regs bit = b + 1 ∧
      Modifies (Block.mk d xs.length).footprint x.mem y.mem := by
  unfold pass advance
  wram_exec *
  wram_call (Scan.exec (s := s) (d := d) (b := b) (t := 0) xs [] _
    (by wram_simp [hn]) (by wram_simp [hs]) (by wram_simp [hd])
    (by wram_simp [hb]) (by wram_simp) (by wram_simp [ho]) (by wram_simp [h2])
    (by wram_simp; rfl) hmem (Block.holdsList_nil _ _) hwords
    (by simpa using length_select_le b 0 xs) hdisj hsfit hdfit
    (by fits) (fits_zero w) h2fit) with y ⟨hym, hysrc, hyout, hyf⟩
  wram_exec *
  wram_call (Scan.exec (s := s) (d := d) (b := b) (t := 1) xs (select b 0 xs) _
    (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by wram_simp)
    (by regs_frame) (by regs_frame) (by wram_simp; exact hyout) hysrc
    (by simpa only [Data.set_mem, List.nil_append] using hym) hwords
    (by rw [← partition, length_partition]) hdisj hsfit hdfit
    (by fits) (by fits) h2fit) with z ⟨hzm, _, _, hzf⟩
  wram_exec *
  wram_simp *
  exact ⟨hzm, fun a hnot => (hzf a hnot).trans (hyf a hnot)⟩

/-- Sort all keys below `2^keyBits` in `keyBits * (22n+15)+5` instructions. The two arrays
have length `n`, are adjacent, and start at caller-supplied `base`. Only these `2n` cells may
change. The sorted block is returned in `src`; it is one of the two original blocks. This
includes empty lists and zero bit bounds. The key-bit bound and both one-past-end addresses
must fit; constant two must fit. No ordering contract is assumed. -/
theorem exec {w base keyBits : ℕ} (xs : List ℕ) (x : Data 16)
    (hn : x.regs len = xs.length) (hs : x.regs src = base)
    (hd : x.regs dst = base + xs.length) (hb : x.regs bits = keyBits)
    (hmem : Block.HoldsList base xs x.mem)
    (hkeys : ∀ v ∈ xs, v < 2 ^ keyBits)
    (hwords : ∀ v ∈ xs, Fits w v)
    (hfit : Fits w (base + 2 * xs.length)) (hbits : Fits w keyBits) (h2 : Fits w 2) :
    ∃ y, ExecWithin w code x y (timeBound xs.length keyBits) ∧
      Block.HoldsList (y.regs src) (passes keyBits xs) y.mem ∧
      (passes keyBits xs).Perm xs ∧ (passes keyBits xs).Pairwise (· ≤ ·) ∧
      (y.regs src = base ∨ y.regs src = base + xs.length) ∧
      Modifies (Block.mk base (2 * xs.length)).footprint x.mem y.mem := by
  let n := xs.length
  wram_exec * [code]
  wram_loop_count
    (fun j y =>
      ((y.regs src = base ∧ y.regs dst = base + n) ∨
        (y.regs src = base + n ∧ y.regs dst = base)) ∧
      Block.HoldsList (y.regs src) (passes j xs) y.mem ∧
      Modifies (Block.mk base (2 * n)).footprint x.mem y.mem)
    limit keyBits cost (22 * n + 13) [hb]
  · refine ⟨Or.inl ⟨by wram_simp [hs], by wram_simp [hd, n]⟩, ?_, Modifies.refl _ _⟩
    wram_simp [passes, hs, hmem]
  · intro j hlt vr mem hj ⟨hyp, hym, hyf⟩
    have hl : (passes j xs).length = n := (passes_perm _ _).length_eq
    have hdisj : vr src + n ≤ vr dst ∨ vr dst + n ≤ vr src := by
      rcases hyp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hsfit : Fits w (vr src + n) := by rcases hyp with ⟨h1, _⟩ | ⟨h1, _⟩ <;> fits
    have hdfit : Fits w (vr dst + n) := by rcases hyp with ⟨_, h2⟩ | ⟨_, h2⟩ <;> fits
    wram_call (pass_exec (passes j xs) _ ..)
        [hn, hl, hj, hym, fun v hv => hwords v ((passes_perm _ _).mem_iff.mp hv),
          hl.symm ▸ hdisj, hl.symm ▸ hsfit, hl.symm ▸ hdfit,
          (by fits : Fits w (j + 1)), h2]
      with z ⟨hzm, hzs, hzd, hzb, hzf⟩
    refine ⟨by rw [hl], hzb, ?_, by rw [hzs, passes]; exact hzm, fun a hnot => ?_⟩
    · rw [hzs, hzd]
      exact hyp.symm.imp And.symm And.symm
    · refine (hzf a fun ha => hnot ?_).trans (by wram_simp [hyf a hnot])
      simp only [Block.mem_footprint, Block.Owns, hl] at ha ⊢
      rcases hyp with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  · intro vr mem _ ⟨hyp, hym, hyf⟩
    exact ⟨by simp only [timeBound, n]; ring_nf; omega, hym, (passes_correct keyBits xs hkeys).1,
      (passes_correct keyBits xs hkeys).2, hyp.imp And.left And.left, hyf⟩

end Cslib.Algorithms.WordRAM.RadixSort
