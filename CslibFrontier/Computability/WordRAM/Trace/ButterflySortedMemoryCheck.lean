/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyMemory
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native comparison of a sorted memory event

After the memory events of a register trace are sorted by address, each event is checked against
its predecessor (`Memory.check`). A write accepts immediately. A read must observe the value of
the preceding event when the addresses agree, and its own initial value at the first event of an
address. This file gives a fixed exact word-RAM program on ten registers that makes this check
from the unsigned values of the bit fields of the two events, in at most nine steps.

## Main definitions

* `Butterfly.SortedMemoryCheck.code`: the comparison program.
* `Butterfly.SortedMemoryCheck.initial`: its starting registers, given the field values.
* `Butterfly.SortedMemoryCheck.payloadInitial`: the starting registers for a serialized event and
  its optional predecessor.
* `Butterfly.SortedMemoryCheck.verdict`: the register holding the Boolean verdict.

## Main results

* `Butterfly.SortedMemoryCheck.payload_exec`: the program writes a Boolean verdict that holds
  exactly when `Memory.check` holds, leaving memory unchanged.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryCheck

open Layers

private abbrev tag : Fin 10 := 0
private abbrev present : Fin 10 := 1
private abbrev address : Fin 10 := 2
private abbrev value : Fin 10 := 3
private abbrev initialValue : Fin 10 := 4
private abbrev previousAddress : Fin 10 := 5
private abbrev previousValue : Fin 10 := 6
private abbrev zero : Fin 10 := 7
private abbrev one : Fin 10 := 8

/-- The index of the register where `code` writes its Boolean verdict on the sorted event. -/
abbrev verdict : Fin 10 := 9

private def yes : Code .exact 10 := .op (.const verdict 1)
private def no : Code .exact 10 := .op (.const verdict 0)

private def compare (target : Fin 10) : Code .exact 10 :=
  .branch (.eq value target) yes no

/-- Decide one sorted read or write from the unsigned values of its fields. -/
def code : Code .exact 10 :=
  .branch (.eq tag one) yes <|
    .branch (.eq present zero) (compare initialValue) <|
      .branch (.eq address previousAddress) (compare previousValue) (compare initialValue)

/-- The starting registers of `code`: the write tag, the predecessor flag, the address, observed
and initial values of the event, the address and value of the preceding event, the constants
`0` and `1`, and the verdict. -/
@[expose] def initial (isWrite hasPrevious : Bool) (addr observed start oldAddr oldValue : ℕ)
    (mem : ℕ → ℕ) : Data 10 :=
  ⟨![isWrite.toNat, hasPrevious.toNat, addr, observed, start, oldAddr, oldValue, 0, 1, 0], mem⟩

private theorem exec {m : ℕ} (isWrite hasPrevious : Bool)
    (addr observed start oldAddr oldValue : ℕ) (mem : ℕ → ℕ) (hOne : Fits m 1) :
    ∃ y, ExecWithin m code (initial isWrite hasPrevious addr observed start oldAddr oldValue mem) y
        9 ∧ y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ isWrite = true ∨
        observed = if hasPrevious = true ∧ addr = oldAddr then oldValue else start) := by
  cases isWrite <;> cases hasPrevious <;>
    wram_exec [code, compare, yes, no, initial, Matrix.cons_val, tag, present, one, zero,
      address, previousAddress, value, initialValue, previousValue, hOne] <;>
    simp_all [Data.set_regs_self, initial]

/-- The starting registers of `code` for the serialized event `curr` and, when `hasPrevious`
holds, its predecessor `old`; each field enters as its unsigned value `BitString.equivFin`. -/
@[expose] def payloadInitial (a w : ℕ) (curr old : BitString (Memory.fields a w))
    (hasPrevious : Bool) (mem : ℕ → ℕ) : Data 10 :=
  initial (curr 0) hasPrevious (BitString.equivFin a (Memory.addr a w curr))
    (BitString.equivFin w (Memory.value a w curr)) (BitString.equivFin w (Memory.initial a w curr))
    (BitString.equivFin a (Memory.addr a w old)) (BitString.equivFin w (Memory.value a w old)) mem

/-- Within nine steps and leaving memory unchanged, `code` writes a Boolean verdict that is `1`
exactly when the event `curr` passes `Memory.check` against its optional predecessor `old`. -/
theorem payload_exec {m a w : ℕ} (curr old : BitString (Memory.fields a w)) (hasPrevious : Bool)
    (mem : ℕ → ℕ) (hOne : Fits m 1) :
    ∃ y, ExecWithin m code (payloadInitial a w curr old hasPrevious mem) y 9 ∧ y.mem = mem ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        Memory.check a w curr (if hasPrevious then some old else none)) := by
  obtain ⟨y, hy, hm, hb, hv⟩ := exec (m := m) (curr 0) hasPrevious
    (BitString.equivFin a (Memory.addr a w curr)) (BitString.equivFin w (Memory.value a w curr))
    (BitString.equivFin w (Memory.initial a w curr)) (BitString.equivFin a (Memory.addr a w old))
    (BitString.equivFin w (Memory.value a w old)) mem hOne
  refine ⟨y, hy, hm, hb, hv.trans ?_⟩
  cases hasPrevious <;> simp only [Memory.check, Fin.val_inj, Equiv.apply_eq_iff_eq,
    Bool.false_eq_true, false_and, true_and, ite_false, ite_true,
    eq_comm (a := Memory.addr a w old)]
  split_ifs <;> simp only [Fin.val_inj, Equiv.apply_eq_iff_eq]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryCheck
