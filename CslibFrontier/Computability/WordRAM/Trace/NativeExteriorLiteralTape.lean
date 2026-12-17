/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords
import all CslibFrontier.Computability.WordRAM.Trace.LinkerWords

/-! # Consume native exterior assignments as literal inputs to a signed diagram -/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.ExteriorChoices

open Cslib.Probability BinaryChoice LinkerWords

/-- A physical diagram with its selected exterior literals supplied by one assignment. -/
noncomputable def assignedDiagram {p n k links : ℕ} (D : Diagram p n links)
    (sites : Fin k ↪ Slot p n) (bits : BitString k) : Diagram p n links where
  endpoint := D.endpoint
  literal := Function.extend sites bits D.literal

/-- The native signed linker sees the selected exterior bits at their original sites. -/
theorem assignedWord_read {p n k links : ℕ} (D : Diagram p n links)
    (sites : Fin k ↪ Slot p n) (bits : BitString k) (paired : BitString links)
    (i : Fin k) (hi : sites i ∉ Set.range D.endpoint) :
    word (assignedDiagram D sites bits) paired (sites i).1 (sites i).2 = bits i := by
  change Function.extend D.endpoint (fun e => paired e.1)
    (Function.extend sites bits D.literal) (sites i) = bits i
  rw [Function.extend_apply' _ _ _ hi, sites.injective.extend_apply]

end Cslib.WordRAM.RegisterTrace.Compiler.ExteriorChoices

end
