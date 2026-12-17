/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.InstructionFetch
public import CslibFrontier.Computability.Circuit.Boolean.CarryLookahead.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Uniform checked addition for a native public RAM instruction

The adder reads two named register words, updates the destination and emits an overflow
flag. The complete binary code of this Boolean register transition can be generated in
polynomial time. The flag selects the native fault outcome on a sum outside the word range.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean

/-- Read the little-endian word of a register from a flattened Boolean register file. -/
@[expose] def regWords {r w : ℕ} (x : BitString (r * w)) (i : Fin r) : ℕ :=
  BitString.equivFin w (BitString.block x i)

open Turing.MultiTapeTM ComputableInPolyTime

end Cslib.WordRAM.RegisterTrace.Compiler
