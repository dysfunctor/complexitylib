/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable

/-!
# Problems in exponential space are decidable

A problem in `EXPSPACE` is decided within a deterministic space bound, so it is decidable
(`Cslib.Complexity.isDecidable_of_mem_EXPSPACE`).

## Main results

* `Cslib.Complexity.isDecidable_of_mem_EXPSPACE`: problems in `EXPSPACE` are decidable.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type*} {enc : α ↪ List Bool} {A : Set α}

/-- **Problems in `EXPSPACE` are decidable.** -/
theorem isDecidable_of_mem_EXPSPACE (hA : A ∈ EXPSPACE enc) : IsDecidable A enc :=
  let ⟨_, _, _, _, hdec⟩ := mem_EXPSPACE_iff.mp hA
  ⟨_, _, hdec⟩

end Cslib.Complexity
