/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyLiteralCopy
public import CslibFrontier.Computability.WordRAM.Trace.JobArrayEmitter
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Public issue of a butterfly bucket's compact description

The description is already in public RAM. A single relocatable program clips the
two row boundaries, reads the selected packed words and appends all of their bits
to the current private job. Costs sum to a fixed amount per bucket and per literal.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.LiteralSlices

open Jobs WordEmitter Layers

/-- Register layout before slice issue. Zero, one, source pointer, description length,
word width, bucket start, bucket capacity and first advice row occupy registers 0–7. -/
def prepare : Code .exact 8 :=
  .seq (.op (.exactBin .add 6 5 6)) <|
  .seq (clipAt 5 7 3) <| .seq (clipAt 6 7 3) <|
  .seq (.op (.exactBin .sub 3 6 5)) (.op (.exactBin .add 2 2 5))

private theorem prepare_exec {w pad length base size src : ℕ} (x : Data 8)
    (hs : x.regs 2 = src) (hl : x.regs 3 = length) (hb : x.regs 5 = base)
    (hc : x.regs 6 = size) (hp : x.regs 7 = pad) (hr : Fits w (base + size))
    (hend : Fits w (src + length)) :
    ∃ y, ExecWithin w prepare x y 15 ∧ y.mem = x.mem ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 4 = x.regs 4 ∧
      y.regs 2 = src + cut pad length base ∧ y.regs 3 = count pad length base size := by
  let first := cut pad length base
  let last := cut pad length (base + size)
  have hle : first ≤ last := by dsimp [first, last, cut]; omega
  have hdiff : Fits w (last - first) := hr.of_le (by dsimp [last, first, cut]; omega)
  have hptr : Fits w (src + first) := hend.of_le (Nat.add_le_add_left (min_le_left ..) _)
  wram_exec [prepare, hb, hc, hr]
  refine WP.of_execWithin (clip_exec _ 5 7 3 (by decide) (by
    wram_simp [hb]
    exact hr.of_le (Nat.le_add_right ..))) ?_
  apply WP.seq
  refine WP.of_execWithin (clip_exec _ 6 7 3 (by decide) (by wram_simp; exact hr)) ?_
  wram_exec [hs, hl, hp, hb, hle, hdiff, hptr, first, last]
  wram_simp [count]

/-- Mixed public instruction block that appends the actual compact description words. -/
def issueCode (pc ret : ℕ) : List (Instruction .exact 8) :=
  (prepare.assemble pc).map Instruction.native ++ arrayCode (pc + prepare.size) ret

/-- Both encodings use the same clipped slice. Tagging costs one additional
instruction per payload bit and preserves the zero register. -/
theorem issueLoop (tag : Bool) {w pad length base size src ret : ℕ}
    (pre post : List (Instruction .exact 8))
    (x : Data 8) (hz : x.regs 0 = 0) (ho : x.regs 1 = 1)
    (hs : x.regs 2 = src) (hl : x.regs 3 = length) (hw : x.regs 4 = w)
    (hb : x.regs 5 = base) (hc : x.regs 6 = size) (hp : x.regs 7 = pad)
    (hr : Fits w (base + size)) (hend : Fits w (src + length))
    (hmem : ∀ j < length, Fits w (x.mem (src + j))) :
    let setup := (prepare.assemble pre.length).map Instruction.native
    let p := pre ++ (setup ++ arrayLoop tag (pre.length + prepare.size) ret) ++ post
    let first := cut pad length base
    let n := count pad length base size
    ∃ y ticks, ticks ≤ ((6 + tag.toNat) * w + 8) * n + 17 ∧
      Emission w p ⟨pre.length, x⟩ ⟨ret, y⟩ ticks
        ((WordEmitter.stream tag (payload x.mem (src + first) w n)).map Command.bit) ∧
      y.mem = x.mem ∧ y.regs 2 = src + first + n ∧ y.regs 0 = 0 := by
  intro setup p first n
  let body := arrayLoop tag (pre.length + prepare.size) ret
  have placed : Cslib.Program.Contains p pre.length setup :=
    ⟨pre, body ++ post, by simp [p, setup, body, List.append_assoc], rfl⟩
  have ready : Installed p (pre.length + prepare.size) body := by
    simpa [p, setup, body, List.append_assoc] using
      installed_append (pre ++ setup) body post
  obtain ⟨a, ⟨cost, hcost, run⟩, am, a0, a1, a4, a2, a3⟩ :=
    prepare_exec x hs hl hb hc hp hr hend
  have range : first + n ≤ length := end_le ..
  obtain ⟨y, out, ym, yz, _, ptr, _, _⟩ := emit_arrayLoop tag ready n w (src + first) a
    (a0.trans hz) (a1.trans ho) a2 a3 (a4.trans hw) (fits_self w)
    (hend.of_le (by omega)) (fun j hj => by
      rw [am, Nat.add_assoc]
      exact hmem (first + j) (by omega))
  refine ⟨y, cost + (((6 + tag.toNat) * w + 8) * n + 2), by omega, ?_, ym.trans am, ptr, yz⟩
  simpa [am] using (Emission.assemble run placed).seq out

/-- Actual native output from the source memory and an arbitrary placement in the enclosing
program. Empty intersections and padding require only constant public work. -/
theorem issue {w pad length base size src ret : ℕ} (pre post : List (Instruction .exact 8))
    (x : Data 8) (hz : x.regs 0 = 0) (ho : x.regs 1 = 1)
    (hs : x.regs 2 = src) (hl : x.regs 3 = length) (hw : x.regs 4 = w)
    (hb : x.regs 5 = base) (hc : x.regs 6 = size) (hp : x.regs 7 = pad)
    (hr : Fits w (base + size)) (hend : Fits w (src + length))
    (hmem : ∀ j < length, Fits w (x.mem (src + j))) :
    let p := pre ++ issueCode pre.length ret ++ post
    let first := cut pad length base
    let n := count pad length base size
    ∃ y ticks, ticks ≤ (6 * w + 8) * n + 17 ∧
      Emission w p ⟨pre.length, x⟩ ⟨ret, y⟩ ticks ((payload x.mem (src + first) w n).map
        Command.bit) ∧ y.mem = x.mem ∧ y.regs 2 = src + first + n := by
  obtain ⟨y, ticks, bound, run, hm, ptr, _⟩ :=
    issueLoop false (ret := ret) pre post x hz ho hs hl hw hb hc hp hr hend hmem
  exact ⟨y, ticks, bound, run, hm, ptr⟩

/-- The total native issue budget over all physical buckets, independent of how many
rows in the full grid are padding or live instructions. -/
theorem total_ticks (w h low t length : ℕ) (cap : length + t ≤ 2 ^ (h + low)) :
    let S := 2 ^ low
    let pad := 2 ^ (h + low) - (length + t)
    (∑ l : Lane h, ((6*w+8) * count pad length (l.val*S) S + 17)) =
      (6*w+8) * length + 17 * 2 ^ h := by
  intro S pad
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_counts h low t length cap]
  simp [Lane, Nat.mul_comm]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.LiteralSlices
