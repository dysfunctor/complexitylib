/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyLiteralIssue
public import CslibFrontier.Computability.WordRAM.Trace.JobDelimitedArrayEmitter

/-! # Delimited literal slices of the compact butterfly description -/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.LiteralSlices

open Jobs WordEmitter Layers

/-- Mixed public instruction block that appends the delimiter-tagged compact literal slice. -/
@[expose] def delimitedIssueCode (pc ret : ℕ) : List (Instruction .exact 8) :=
  (prepare.assemble pc).map Instruction.native ++ delimitedArrayCode (pc + prepare.size) ret

/-- Actual native output from the source memory and an arbitrary placement in the enclosing
program. Empty intersections and padding require only constant public work. -/
theorem issue_delimited {w pad length base size src ret : ℕ}
    (pre post : List (Instruction .exact 8))
    (x : Data 8) (hz : x.regs 0 = 0) (ho : x.regs 1 = 1)
    (hs : x.regs 2 = src) (hl : x.regs 3 = length) (hw : x.regs 4 = w)
    (hb : x.regs 5 = base) (hc : x.regs 6 = size) (hp : x.regs 7 = pad)
    (hr : Fits w (base + size)) (hend : Fits w (src + length))
    (hmem : ∀ j < length, Fits w (x.mem (src + j))) :
    let p := pre ++ delimitedIssueCode pre.length ret ++ post
    let first := cut pad length base
    let n := count pad length base size
    ∃ y ticks, ticks ≤ (7 * w + 8) * n + 17 ∧
      Emission w p ⟨pre.length, x⟩ ⟨ret, y⟩ ticks ((tagBits (payload x.mem (src + first) w n)).map
        Command.bit) ∧ y.mem = x.mem ∧ y.regs 2 = src + first + n ∧ y.regs 0 = 0 := by
  exact issueLoop true (ret := ret) pre post x hz ho hs hl hw hb hc hp hr hend hmem

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.LiteralSlices
