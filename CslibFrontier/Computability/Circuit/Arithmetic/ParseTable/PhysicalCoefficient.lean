/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.ButterflyDiagramAdvice
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.ButterflyCoefficient

/-!
# A fixed closed network for the larger-clock coefficient

The 115-register matching verifier supplies the instructions and initial registers.
Literal writes initialize the diagram memory. All later registers, probes, public
choices and comparator labels are summed inside the same fixed cyclic network.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace BinaryChoice
open Cslib.WordRAM.RegisterTrace.Compiler LinkerWords Butterfly

/-- One constant bounds all decoded data operands of the fixed coefficient verifier. -/
def operandBound : ℕ :=
  ((program.map Jobs.Instruction.native).map fun i => let f := fields (some i)
    max f.first (max f.second f.third)).sum

private theorem operands_fit {w : ℕ} (hw : Fits w operandBound) (pc : ℕ) :
    let f := fields (program.map Jobs.Instruction.native)[pc]?
    Fits w f.first ∧ Fits w f.second ∧ Fits w f.third := by
  dsimp only
  cases hi : (program.map Jobs.Instruction.native)[pc]? with
  | none => simp [fields, Fits]
  | some i =>
    let f := fields (some i)
    have le : max f.first (max f.second f.third) ≤ operandBound := by
      apply List.le_sum_of_mem
      exact List.mem_map.mpr ⟨i, List.mem_of_getElem? hi, rfl⟩
    have bound := hw.of_le le
    exact ⟨bound.of_le (le_max_left ..), bound.of_le ((le_max_left ..).trans (le_max_right ..)),
      bound.of_le ((le_max_right ..).trans (le_max_right ..))⟩

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
