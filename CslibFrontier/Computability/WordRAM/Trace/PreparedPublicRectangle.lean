/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PreparedNativeGraph
import all CslibFrontier.Computability.WordRAM.Trace.PreparedNativeGraph
import all CslibFrontier.Computability.WordRAM.Trace.ChunkProcessor
import all CslibFrontier.Computability.WordRAM.Trace.NativePublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.PreparedGraphCheckers
import all CslibFrontier.Computability.WordRAM.Trace.PackedPublicCount

/-!
# The complete native checker and private input rectangle

The fixed program emits the matching and the full checker words from the
normalized public description. It then writes the private words into the
remainder of the requested rectangle, with blank payloads for the links.

The address plan has exactly the requested number of processor words. The
literal preparation time is bounded by a fixed linear function of the full bit
reservation and the two signed headers.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Jobs Jobs.CheckerPins ConsumerIngress
open scoped Nat

variable {n o : ℕ} (c : Circuit signature n o)

/-- Layout of the reserved processor rectangle and its preceding source headers. -/
structure Rectangle where
  /-- Base of the compiled private header. -/
  privateHeader : ℕ
  /-- Base of the compiled public checker header. -/
  checkerHeader : ℕ
  /-- Base of the normalized circuit source rows. -/
  circuitBase : ℕ
  /-- Start of the physical checker words. -/
  checkerBase : ℕ
  /-- Start of the private words, after the last checker word. -/
  privateBase : ℕ
  /-- Number of checker words. -/
  checkerCount : ℕ
  /-- Number of all remaining words, used for the private chunks and blank padding. -/
  privateCount : ℕ

/-- The private and checker prefixes precede the normalized word tapes. The private
rectangle fills the rest of the full reservation. -/
@[expose] def rectangle (checker processor : Desc) (src width R : ℕ) : Rectangle :=
  let h := src + (processorSlotPrefix processor width).length
  let b := h + (delimit (eDesc checker)).length
  let N := nativeLayout c b
  let P := preparedCheckerLayout c h b width
  let k := Prepared.words c P
  ⟨src, h, b, N.pins, N.pins + k * width, k, R - k⟩

/-- The public processor budget counts precisely the checker rows and the private chunks. -/
theorem packedProcessorCount_eq_rectangle (checker processor : Desc) (src width R w t : ℕ) :
    PublicCount.packedProcessorCount c w width t =
      (rectangle c checker processor src width R).checkerCount + processorCount w width t := by
  rfl

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace.Compiler.PairSweep RegisterTrace.Jobs

end Cslib.WordRAM.Probe.NativeTraceCheck

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Jobs Jobs.CheckerPins ConsumerIngress
open scoped Nat

variable {n o : ℕ} (c : Circuit signature n o)

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
