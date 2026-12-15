/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyLiteralSlices
public import CslibFrontier.Computability.WordRAM.CopyExact
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native copying of a bucket's portion of the description

The boundary arithmetic scans neither rows nor padding. The copy loop reads only
the requested source words and frames all memory outside the private-job payload
segment. The stride can describe word cells or the bit width of a serialized literal.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.LiteralSlices

/-- Clip one row boundary to a source offset, leaving every other register untouched. -/
def clipAt {r : ℕ} (q pad length : Fin r) : Code .exact r :=
  .branch (.lt q pad) (.op (.const q 0))
    (.seq (.op (.exactBin .sub q q pad))
      (.branch (.lt length q) (.op (.copy q length)) (.op (.copy q q))))

/-- Each boundary is processed in at most six ticks, even outside the description. -/
theorem clip_exec {w r : ℕ} (x : Data r) (q pad length : Fin r) (hq : q ≠ length)
    (hf : Fits w (x.regs q)) :
    ExecWithin w (clipAt q pad length) x
      (x.set q (cut (x.regs pad) (x.regs length) (x.regs q))) 6 := by
  have hd := hf.of_le (Nat.sub_le (x.regs q) (x.regs pad))
  wram_exec [clipAt, hq, Ne.symm hq, hd, fits_zero w]
  · simp [cut, Nat.sub_eq_zero_of_le hc.le]
  · simp [cut, Nat.min_eq_left hc.le, Data.set, Function.update_idem]
  · simp [cut, Nat.min_eq_right (Nat.le_of_not_gt hc), Data.set, Function.update_idem]

/-- Scale a pair of clipped endpoints to physical memory addresses. -/
def scale : Code .exact 7 :=
  .seq (.op (.exactBin .sub 2 5 4)) <|
  .seq (.op (.exactBin .mul 2 2 6)) <|
  .seq (.op (.exactBin .mul 4 4 6)) (.op (.exactBin .add 0 0 4))

/-- Inputs are the description base, destination, number of literals, padding length,
bucket base, bucket size and literal stride, in that register order. -/
def copyCode : Code .exact 7 :=
  .seq (.op (.exactBin .add 5 4 5)) <|
  .seq (clipAt 4 3 2) <| .seq (clipAt 5 3 2) <| .seq scale ArrayCopy.exactProgram

/-- Copy exactly the sliced literal data, with constant boundary work even for a bucket
entirely outside the initialization segment. Every other memory address is framed. -/
theorem copy_exec {w : ℕ} (src dst length pad base size stride : ℕ) (x : Data 7)
    (h0 : x.regs 0 = src) (h1 : x.regs 1 = dst) (h2 : x.regs 2 = length)
    (h3 : x.regs 3 = pad) (h4 : x.regs 4 = base) (h5 : x.regs 5 = size)
    (h6 : x.regs 6 = stride) (hone : Fits w 1) (hrow : Fits w (base + size))
    (hend : Fits w (src + length * stride)) (hsep : src + length * stride ≤ dst)
    (hdst : Fits w (dst + count pad length base size * stride)) :
    let first := cut pad length base
    let n := count pad length base size * stride
    ∃ y, ExecWithin w copyCode x y (7 * n + 21) ∧
      y.mem = ArrayCopy.copyPrefix x.mem (src + first * stride) dst n := by
  intro first n
  let last := cut pad length (base + size)
  have hle : first ≤ last := by dsimp [first, last, cut]; omega
  have hsum : src + first * stride + n ≤ src + length * stride := by
    simpa only [Nat.add_mul, Nat.add_assoc, first, n] using
      Nat.add_le_add_left (Nat.mul_le_mul_right stride (end_le pad length base size)) src
  have hdiff : Fits w (last - first) := hrow.of_le (by dsimp [last, first, cut]; omega)
  have hn : Fits w n := hdst.of_le (Nat.le_add_left ..)
  have hsrc := hend.of_le ((Nat.le_add_right ..).trans hsum)
  have hoff := hsrc.of_le (Nat.le_add_left ..)
  wram_exec [copyCode, h4, h5, hrow]
  refine WP.of_execWithin (clip_exec _ 4 3 2 (by decide) (by
    wram_simp [h4]
    exact hrow.of_le (Nat.le_add_right ..))) ?_
  apply WP.seq
  refine WP.of_execWithin (clip_exec _ 5 3 2 (by decide) (by wram_simp; exact hrow)) ?_
  change Fits w ((last - first) * stride) at hn
  wram_exec [scale, h0, h2, h3, h4, h6, hle, hdiff, hn, hoff, hsrc, n, count, first, last]
  refine WP.name ?_
  intro y hy
  have regs : y.regs 0 = src + first * stride ∧ y.regs 1 = dst ∧ y.regs 2 = n := by
    wram_simp [hy, h1, first, last, n, count]
  obtain ⟨z, hz, hm, _⟩ := ArrayCopy.exec_exact_with_registers y hone
    (by simpa only [ArrayCopy.src, ArrayCopy.len, regs.1, regs.2.2] using hend.of_le hsum)
    (by simpa only [ArrayCopy.dst, ArrayCopy.len, regs.2.1, regs.2.2] using hdst)
    (Or.inl (by simpa only [ArrayCopy.src, ArrayCopy.len, ArrayCopy.dst, regs.1, regs.2.2, regs.2.1]
        using hsum.trans hsep))
  rw [show y.regs ArrayCopy.len = n from regs.2.2] at hz
  have mem : y.mem = x.mem := by wram_simp [hy]
  refine WP.of_execWithin hz ?_
  refine ⟨by omega, ?_⟩
  simpa only [ArrayCopy.src, ArrayCopy.len, ArrayCopy.dst, regs.1, regs.2.2, regs.2.1, mem]
    using hm

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.LiteralSlices
