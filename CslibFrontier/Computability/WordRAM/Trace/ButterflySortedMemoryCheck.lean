/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyMemory
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyMemory
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native comparison of a sorted memory event

A write accepts immediately. A read must match the preceding value when the
addresses agree, and its initial value at the first event of an address.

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

/-- Boolean verdict for the sorted event. -/
abbrev verdict : Fin 10 := 9

private def yes : Code .exact 10 := .op (.const verdict 1)
private def no : Code .exact 10 := .op (.const verdict 0)

private def compare (target : Fin 10) : Code .exact 10 :=
  .branch (.eq value target) yes no

/-- Decide one sorted read or write from its physically decoded words. -/
def code : Code .exact 10 :=
  .branch (.eq tag one) yes <|
    .branch (.eq present zero) (compare initialValue) <|
      .branch (.eq address previousAddress) (compare previousValue) (compare initialValue)

/-- The scalar field order is tag, predecessor flag, address, observed and initial values,
preceding address and preceding value. -/
@[expose] def initial (isWrite hasPrevious : Bool) (addr observed start oldAddr oldValue : ℕ)
    (mem : ℕ → ℕ) : Data 10 :=
  ⟨![isWrite.toNat, hasPrevious.toNat, addr, observed, start, oldAddr, oldValue, 0, 1, 0], mem⟩

/-- Every valid word combination has an exact binary comparison verdict within nine ticks. -/
theorem exec {m : ℕ} (isWrite hasPrevious : Bool) (addr observed start oldAddr oldValue : ℕ)
    (mem : ℕ → ℕ) (hOne : Fits m 1) :
    ∃ y, ExecWithin m code (initial isWrite hasPrevious addr observed start oldAddr oldValue mem) y
        9 ∧ y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ isWrite = true ∨
        observed = if hasPrevious = true ∧ addr = oldAddr then oldValue else start) := by
  cases isWrite <;> cases hasPrevious <;>
    wram_exec [code, compare, yes, no, initial, Matrix.cons_val, tag, present, one, zero,
      address, previousAddress, value, initialValue, previousValue, hOne] <;>
    simp_all [Data.set_regs_self, initial]

/-- The unsigned word produced by the physical bit-field scanner. -/
@[expose] def decode {n : ℕ} (u : BitString n) : ℕ := (BitString.equivFin n u).val

/-- Unsigned equality of the scanned words is the exact bit-field equality. -/
theorem decode_eq {n : ℕ} {a b : BitString n} : decode a = decode b ↔ a = b := by
  exact ⟨fun h => (BitString.equivFin n).injective (Fin.ext h), congrArg decode⟩

/-- Place the fields of the current event and its optional predecessor into the comparison bank. -/
def payloadInitial (a w : ℕ) (curr old : BitString (Memory.fields a w)) (hasPrevious : Bool)
    (mem : ℕ → ℕ) : Data 10 :=
  initial (curr 0) hasPrevious (decode (Memory.addr a w curr)) (decode (Memory.value a w curr))
    (decode (Memory.initial a w curr)) (decode (Memory.addr a w old))
    (decode (Memory.value a w old)) mem

/-- The actual equality of unsigned field reads is the repository's sorted memory predicate. -/
theorem payload_exec {m a w : ℕ} (curr old : BitString (Memory.fields a w)) (hasPrevious : Bool)
    (mem : ℕ → ℕ) (hOne : Fits m 1) :
    ∃ y, ExecWithin m code (payloadInitial a w curr old hasPrevious mem) y 9 ∧ y.mem = mem ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        Memory.check a w curr (if hasPrevious then some old else none)) := by
  obtain ⟨y, hy, hm, hb, hv⟩ := exec (curr 0) hasPrevious (decode (Memory.addr a w curr))
    (decode (Memory.value a w curr)) (decode (Memory.initial a w curr))
    (decode (Memory.addr a w old)) (decode (Memory.value a w old)) mem hOne
  refine ⟨y, hy, hm, hb, hv.trans ?_⟩
  cases hasPrevious
  · simp only [Bool.false_eq_true, false_and, ite_false, decode_eq, Memory.check]
  · simp only [true_and, ite_true, decode_eq, Memory.check]
    by_cases h : Memory.addr a w curr = Memory.addr a w old
    · simp only [h, eq_comm, ite_true, decode_eq]
    · have hn : Memory.addr a w old ≠ Memory.addr a w curr := Ne.symm h
      simp only [h, hn, ite_false, decode_eq]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryCheck
