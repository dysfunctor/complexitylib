/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobArrayEmitter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame

/-! # Native emission of delimited packed words -/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.WordEmitter

/-- The standard binary delimiter is a tagged payload and one false terminator. -/
theorem delimit_eq_tagBits (bits : List Bool) :
    Cslib.Encoding.delimit bits = tagBits bits ++ [false] := by
  simp only [tagBits, Cslib.Encoding.delimit]

/-- Registers 0 and 1 hold zero and one. Registers 5 and 6 hold the packed value
and number of remaining bits. Only registers 6 and 7 are modified. -/
@[expose] def delimitedWordCode (pc ret : ℕ) : List (Instruction .exact 8) :=
  wordLoop true pc ret

/-- Registers 2, 3 and 4 hold source pointer, remaining word count and payload width. -/
@[expose] def delimitedArrayCode (pc ret : ℕ) : List (Instruction .exact 8) :=
  arrayLoop true pc ret

/-- A relocatable public loop with its exact number of native ticks and emitted bits,
including the empty slice. The running state at the exit can execute an arbitrary
continuation of the same public program. -/
theorem emit_delimited_array {w pc ret : ℕ} {p : List (Instruction .exact 8)}
    (atCode : Installed p pc (delimitedArrayCode pc ret)) (n width src : ℕ) (x : Data 8)
    (hz : x.regs 0 = 0) (ho : x.regs 1 = 1) (hs : x.regs 2 = src) (hn : x.regs 3 = n)
    (hw : x.regs 4 = width) (hwidth : Fits w width) (hend : Fits w (src + n))
    (hmem : ∀ j < n, Fits w (x.mem (src + j))) :
    ∃ y, Emission w p ⟨pc,x⟩ ⟨ret,y⟩ ((7 * width + 8) * n + 2)
        ((tagBits (payload x.mem src width n)).map Command.bit) ∧
      y.mem = x.mem ∧ y.regs 0 = 0 ∧ y.regs 1 = 1 ∧ y.regs 2 = src + n ∧
      y.regs 3 = 0 ∧ y.regs 4 = width :=
  emit_arrayLoop true atCode n width src x hz ho hs hn hw hwidth hend hmem

end Cslib.WordRAM.RegisterTrace.Jobs.WordEmitter
