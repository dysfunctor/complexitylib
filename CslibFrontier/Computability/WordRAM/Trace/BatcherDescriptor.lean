/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import all CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepCircuit
public import CslibFrontier.Computability.Circuit.Boolean.Sorting.LayerEncoding
import CslibFrontier.Computability.Circuit.Boolean.Comparison.KeyEncoding
import all CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Normalized native gate rows for a Batcher layer

Each physical pair uses the same local compare-exchange template. The native
relocator emits its exact slice of the layer with the two gathered input rows
and the gate frontier for that slice.

## References

* [Batcher, *Sorting Networks and Their Applications*][Batcher1968]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation

open Circuits Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime
open bitonicLayerCircuit

/-- The actual local compare-exchange template used by the traced Batcher layer. -/
def comparator {k r : ℕ} (key : Fin k → Fin r) (up : Bool) :
    Circuit signature (r + r) (2 + (r + r)) :=
  bitonicSortTraceCircuit.pair
    (Formula.lexLt (Fin.natAdd r ∘ key) (Fin.castAdd r ∘ key)).toCircuit up

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation
