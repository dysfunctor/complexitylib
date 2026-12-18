/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.InstructionFetch
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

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

open Circuits Circuits.Boolean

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

/-- Feed one shared fetched batch and each slot's auxiliary bits into a replicated datapath. -/
@[expose] def afterFetch {a q n m : ℕ} (t : ℕ) (rom : Circuit signature (t * a) (t * q))
    (c : Circuit signature (q + n) m) : Circuit signature (t * a + t * n) (t * m) :=
  (c.replicate t).comp ((Circuit.wiring signature (rowPins q n t)).comp
    ((rom.comp (Circuit.wiring signature (Fin.castAdd _))).append
      (Circuit.wiring signature (Fin.natAdd (t * a)))))

/-- Interleaving slots costs only the shared fetch and the replicated per-row gates. -/
theorem size_afterFetch {a q n m : ℕ} (t : ℕ) (rom : Circuit signature (t * a) (t * q))
    (c : Circuit signature (q + n) m) :
    (afterFetch t rom c).size = rom.size + t * c.size := by simp [afterFetch]

/-- The interleaving feeds each decoded row and the corresponding auxiliary block together. -/
theorem block_afterFetch {a q n m : ℕ} (t : ℕ) (rom : Circuit signature (t * a) (t * q))
    (c : Circuit signature (q + n) m) (pcs : BitString (t * a)) (xs : BitString (t * n))
    (j : Fin t) :
    BitString.block ((afterFetch t rom c).eval interpretation (Fin.append pcs xs)) j =
      c.eval interpretation (Fin.append (BitString.block (rom.eval interpretation pcs) j)
        (BitString.block xs j)) := by
  simp only [afterFetch, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
    Circuit.eval_replicate, block_blockMap, Function.comp_def, Fin.append_left, Fin.append_right]
  apply congrArg (c.eval interpretation)
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
    simp only [BitString.block_apply, rowPins, Equiv.symm_apply_apply, Fin.addCases_left,
      Fin.addCases_right, Fin.append_left, Fin.append_right]


open Turing.MultiTapeTM ComputableInPolyTime

end Cslib.WordRAM.RegisterTrace.Compiler
