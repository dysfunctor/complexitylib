/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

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
    (start w s n k p links 0 (diagramImage w k endpoint literal ν)).Bounded w := by
  have hc : Fits w (NativeVerifier.space s n k p) := hf.of_le (by omega)
  have hn : Fits w n := hf.of_le (by omega)
  have hp : Fits w p := hf.of_le (by omega)
  have hstride : Fits w (6 * (k + 1)) := hf.of_le (by omega)
  exact NativeLinked.start_bounded ν _ 0 links hp hc hstride hn hq
    (diagramImage.fits w k endpoint literal ν hp hn hc hstride hq) ((Nat.zero_add _).le.trans hsep)

/-- Allocate the row bits remaining above the bucket, with one cursor even for a short clock. -/
def laneBits (clock low : ℕ) := max 1 (Nat.clog 2 clock - low)

/-- The lane/offset split covers the full clock. Rounding uses at most twice the larger
of the actual clock and one bucket. -/
theorem capacity_laneBits (clock low : ℕ) :
    clock ≤ 2 ^ (laneBits clock low + low) ∧
      2 ^ (laneBits clock low + low) ≤ 2 * max clock (2 ^ low) := by
  have cover := Nat.le_pow_clog (b := 2) (by decide) clock
  constructor
  · refine cover.trans (Nat.pow_le_pow_right (by decide) ?_)
    unfold laneBits
    omega
  · by_cases hs : Nat.clog 2 clock ≤ low
    · rw [laneBits, Nat.sub_eq_zero_of_le hs]
      simp only [pow_add]
      exact Nat.mul_le_mul_left _ (le_max_right ..)
    · have he : laneBits clock low + low = Nat.clog 2 clock := by unfold laneBits; omega
      rw [he]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.clog 2 clock ≠ 0 by omega)
      have hlt : 2 ^ j < clock := (Nat.lt_clog_iff_pow_lt (b := 2) (by decide)).mp (by omega)
      rw [hj, pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left 2 (hlt.le.trans (le_max_left ..))

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
