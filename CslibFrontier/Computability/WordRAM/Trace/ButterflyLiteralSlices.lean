/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock

/-!
# Literal slices of the physical public description

The padding is before the first advice write. Each bucket receives an interval of
the original description by intersecting its absolute row range with that write
segment. The interval lengths sum to exactly the original description length.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.LiteralSlices

open Layers Probe

/-- Number of description words strictly preceding the given physical row. -/
def cut (pad length row : ℕ) := min length (row - pad)

/-- Source words to copy for a bucket with the stated first row and capacity. -/
def count (pad length base size : ℕ) := cut pad length (base + size) - cut pad length base

/-- The copied interval is exactly the set of description addresses physically in the bucket. -/
theorem mem_iff {pad length base size i : ℕ} :
    cut pad length base ≤ i ∧ i < cut pad length base + count pad length base size ↔
      i < length ∧ base ≤ pad + i ∧ pad + i < base + size := by
  simp only [cut, count]
  omega

/-- Source offsets and lengths always remain within the description. -/
theorem end_le (pad length base size : ℕ) :
    cut pad length base + count pad length base size ≤ length := by
  simp only [cut, count]
  omega

/-- A bucket never receives more words than it has physical rows. -/
theorem count_le (pad length base size : ℕ) : count pad length base size ≤ size := by
  simp only [count, cut]
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.LiteralSlices
