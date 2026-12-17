/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PreparedGraphCheckers
public import CslibFrontier.Computability.WordRAM.Trace.NativePublicGraph
public import CslibFrontier.Computability.WordRAM.Trace.PackedPublicCount
import all CslibFrontier.Computability.WordRAM.Trace.PackedAddress
import all CslibFrontier.Computability.WordRAM.Trace.PackedPinRecord
import all CslibFrontier.Computability.WordRAM.Trace.ConsumerIngress
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepInit
import all CslibFrontier.Computability.WordRAM.Trace.PublicWordBounds
import all CslibFrontier.Computability.WordRAM.Trace.PreparedGraphCheckers
import all CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.NativePublicGraph

/-!
# Native matching and fully prepared physical checker words

From the exact normalized circuit tapes, one fixed native program writes
every matched endpoint and every physical checker word. The checker word
preparation writes the literal description, starts from a zero baseline, and
then writes each live tag and eight truth-table bits at the actual checker
record. The signed header and the matching survive the checker pin pass.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Jobs Jobs.CheckerPins ConsumerIngress
open scoped Nat

variable {n o : ℕ} (c : Circuit signature n o)

/-- The native graph layout reserves the checker tag tape and physical checker words. -/
def preparedCheckerLayout (headerSource base width : ℕ) : Prepared.Layout :=
  let N := nativeLayout c base
  ⟨headerSource, N.opcodes, N.tags, N.pins, width⟩

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
