/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Countable

/-!
# Countability and decidability of `PSPACE`

Problems in `PSPACE` are decidable (`Cslib.Complexity.isDecidable_of_mem_PSPACE`), and there are
countably many decidable problems (`Turing.MultiTapeTM.countable_setOf_isDecidable`), so `PSPACE`
is countable (`Cslib.Complexity.countable_PSPACE`).

## Main results

* `Cslib.Complexity.isDecidable_of_mem_PSPACE`: problems in `PSPACE` are decidable.
* `Cslib.Complexity.countable_PSPACE`: there are countably many problems in `PSPACE`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type*} {enc : α ↪ List Bool}

/-- **Problems in `PSPACE` are decidable.** -/
theorem isDecidable_of_mem_PSPACE {A : Set α} (hA : A ∈ PSPACE enc) : IsDecidable A enc :=
  let ⟨t, s, _, hdec⟩ := mem_PSPACE_iff.mp hA
  ⟨t, s, hdec⟩

/-- **There are countably many problems in `PSPACE`.** -/
theorem countable_PSPACE (enc : α ↪ List Bool) : (PSPACE enc).Countable :=
  (countable_setOf_isDecidable enc).mono fun _ => isDecidable_of_mem_PSPACE

end Cslib.Complexity
