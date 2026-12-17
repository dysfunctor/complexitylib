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

private abbrev graphBank : Fin 107 ↪ Fin 147 := Fin.castAddEmb 40
private abbrev privateBank : Fin 40 ↪ Fin 147 := Fin.natAddEmb 107

private theorem separated (i : Fin 107) (j : Fin 40) : graphBank i ≠ privateBank j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = 107 + j.val at hv
  omega

/-- The full physical reservation ends at precisely the requested capacity. -/
theorem rectangle_end (checker processor : Desc) (src width R : ℕ)
    (hcheck : (rectangle c checker processor src width R).checkerCount ≤ R) :
    let L := rectangle c checker processor src width R
    L.privateBase + L.privateCount * width = L.checkerBase + R * width := by
  let L := rectangle c checker processor src width R
  have h : L.checkerCount + L.privateCount = R := by
    change L.checkerCount + (R - L.checkerCount) = R
    exact Nat.add_sub_of_le hcheck
  change L.checkerBase + L.checkerCount * width + L.privateCount * width = _
  rw [Nat.add_assoc, ← Nat.add_mul, h]

/-- Time to produce the entire scratch, pair tape and rectangular processor baselines. -/
def rectangleClock (checker processor : Desc) (src width R : ℕ) : ℕ :=
  let L := rectangle c checker processor src width R
  preparedGraphClock c checker L.checkerHeader L.circuitBase width +
    ((3 * (delimit (eDesc processor)).length + 1 +
      (20 * (headerWidth width + width.sqrt + width / 8) + 30)) +
      (13 * (L.privateCount * width) + 2))

/-- The public processor budget counts precisely the checker rows and the private chunks. -/
theorem packedProcessorCount_eq_rectangle (checker processor : Desc) (src width R w t : ℕ) :
    PublicCount.packedProcessorCount c w width t =
      (rectangle c checker processor src width R).checkerCount + processorCount w width t := by
  rfl

/-- The canonical allocation leaves space for every reserved private chunk. -/
theorem rectangle_room (checker processor : Desc) (src width w t R : ℕ)
    (hbudget : PublicCount.packedProcessorCount c w width t ≤ R) :
    processorCount w width t ≤ (rectangle c checker processor src width R).privateCount := by
  rw [packedProcessorCount_eq_rectangle c checker processor src width R] at hbudget
  change processorCount w width t ≤ R - (rectangle c checker processor src width R).checkerCount
  omega

/-- Under the processor cap, the clock for all literal baselines is linear in the
whole rectangle, including the unused processor words. -/
theorem rectangleClock_le_budget (checker processor : Desc) (src width w t R : ℕ)
    (hw : 24 ≤ width) (hbudget : PublicCount.packedProcessorCount c w width t ≤ R) :
    rectangleClock c checker processor src width R ≤
      2461 * (R * width) + 611 * width +
        3 * ((delimit (eDesc checker)).length + (delimit (eDesc processor)).length) +
        20 * (headerWidth width + width.sqrt + width / 8) + 48 := by
  let L := rectangle c checker processor src width R
  have h := preparedGraphClock_le_volume c checker L.checkerHeader L.circuitBase width w t hw
  have h₁ := Nat.mul_le_mul_left 2448 (Nat.mul_le_mul_right width hbudget)
  have hcount : L.privateCount ≤ R := Nat.sub_le ..
  have h₂ := Nat.mul_le_mul_left 13 (Nat.mul_le_mul_right width hcount)
  have h₃ : 2448 * (R * width) + 13 * (R * width) = 2461 * (R * width) := by ring
  change preparedGraphClock c checker L.checkerHeader L.circuitBase width +
      ((3 * (delimit (eDesc processor)).length + 1 +
        (20 * (headerWidth width + width.sqrt + width / 8) + 30)) +
        (13 * (L.privateCount * width) + 2)) ≤ _
  omega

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
