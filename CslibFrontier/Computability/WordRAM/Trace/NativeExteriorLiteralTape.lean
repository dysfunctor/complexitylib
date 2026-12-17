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

end Cslib.WordRAM.RegisterTrace.Compiler.ExteriorChoices

end
