/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyCapacity
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagramEvaluator
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyTraceCount

/-!
# The larger-clock coefficient through the closed memory butterfly

The physical memory-check tensor is instantiated at each register history of the
actual 115-register coefficient program. A single choice of lane and bucket sizes
covers every history. Summing over public slots gives the diagram coefficient.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.RegisterTrace.Compiler LinkerWords

/-- The linker and verifier banks fit for any endpoint image that ends in the record area. -/
theorem diagramImage.start_bounded {w s n k p links : ℕ}
    (endpoint : Fin links × Fin 2 → Slot p n) (literal : Slot p n → Bool)
    (ν : Param (n * 2) s n →₀ ℕ) (hsep : 4 * links ≤ p * k * 6)
    (hf : Fits w (NativeVerifier.space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2))
    (hq : ∀ a, Fits w (ν a)) :
    (start w s n k p links 0 (diagramImage k endpoint literal ν)).Bounded w := by
  have hc : Fits w (NativeVerifier.space s n k p) := hf.of_le (by omega)
  have hn : Fits w n := hf.of_le (by omega)
  have hp : Fits w p := hf.of_le (by omega)
  have hstride : Fits w (6 * (k + 1)) := hf.of_le (by omega)
  exact NativeLinked.start_bounded _ 0 links hp hc (hstride.of_le (by omega))
    (diagramImage.fits w k endpoint literal ν (hp.of_le (by omega))
      (hn.of_le (by omega)) (hf.of_le (by omega)) hq) ((Nat.zero_add _).le.trans hsep)

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
