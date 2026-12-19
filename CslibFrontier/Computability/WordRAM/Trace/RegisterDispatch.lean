/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.InstructionFetch
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Shared opcode dispatch for register-writing operations

The fetched opcode selects immediate, copy, width, addition, bitwise AND, OR or XOR.
Each tick computes two addressed reads, one carry-aware addition and one masked
register write. The opcode indicators choose the word and its fault flag.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

/-- Width of the one-hot opcode and three word buses. -/
abbrev aluWidth (w : ℕ) := 32 + (w + (w + w))


/-- Read a register file and fault flag as the outcome of a sequential writing instruction. -/
@[expose] def writeOutcome {r w : ℕ} (out : BitString (r * w + 1)) (pc : ℕ)
    (mem : ℕ → ℕ) : Outcome r :=
  if out (Fin.last (r * w)) then .fault else .next ⟨pc + 1, regWords (Fin.init out), mem⟩


/-- Interleave one fetched row and its auxiliary input block at each time slot. -/
@[expose] def rowPins (q n ticks : ℕ) : Fin (ticks * (q + n)) → Fin (ticks * q + ticks * n) :=
  fun ij =>
    let pair := finProdFinEquiv.symm ij
    Fin.addCases (fun i => Fin.castAdd _ (finProdFinEquiv (pair.1,i)))
      (fun i => Fin.natAdd _ (finProdFinEquiv (pair.1,i))) pair.2

end Cslib.WordRAM.RegisterTrace.Compiler
