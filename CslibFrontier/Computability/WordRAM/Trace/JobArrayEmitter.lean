/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobWordEmitter

/-!
# Issuing consecutive packed public words

A single flat native program reads a bounded slice of public memory and appends
its bits to the current private job. A zero-length slice emits no command. The
code advances its pointer and preserves its source memory and width register.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.WordEmitter

/-- High-bit-first job payload of consecutive packed public words. -/
def payload (mem : ℕ → ℕ) (src width : ℕ) (words : ℕ) : List Bool :=
  (List.ofFn fun i : Fin words => digits (mem (src + i.val)) width).flatten

end Cslib.WordRAM.RegisterTrace.Jobs.WordEmitter
