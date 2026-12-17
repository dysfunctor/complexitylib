/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import all CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterTrace
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedReadTrace
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterTrace
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph

/-!
# Exact wire ordinals of the augmented writer's two substitutions
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.WriterPins

open Circuits Circuits.Boolean Probe
open Compiler.EventOutput Compiler.PublicCount

/-- The original read-check's exact two-constant input circuit. -/
def readSubstitution {a w u n : ℕ} (addr : Fin n → Fin (2 ^ a)) :
    Circuit signature (u * ((a + (w + 1)) + 1) + n) ((u + n) * ((a + (w + 1)) + 1)) :=
  substituteCircuit (readTracePins (w := w) (u := u) addr)

/-- The original writer-check's exact two-constant input circuit. -/
def commandSubstitution {a w d u n : ℕ} (src : Fin d → Fin (2 ^ a)) :
    Circuit signature (d + (u * ((a + (w + 1)) + 1) + n)) ((d + u) * ((a + (w + 1)) + 1) + n) :=
  substituteCircuit (commandPins (w := w) (u := u) (n := n) src)

end Cslib.WordRAM.RegisterTrace.Jobs.WriterPins
