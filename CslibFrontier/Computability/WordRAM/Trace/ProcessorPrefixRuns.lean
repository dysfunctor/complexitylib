/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ProcessorFrames
import all CslibFrontier.Computability.WordRAM.Trace.ChunkProcessor
import all CslibFrontier.Computability.WordRAM.Trace.ChunkParser
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InPlace

/-!
# Literal unary runs in the private processor prefix

The fixed program is followed by the three framed size parameters. Each
parameter contributes a contiguous true run and one false tag. The formula
gives their exact lengths independently of the private payload or padding.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- A doubled, delimited unary parameter is one contiguous true run and one false tag. -/
def processorUnaryRun (value : ℕ) : List Bool := List.replicate (4 * value + 1) true ++ [false]

private theorem doubled_true (k : ℕ) : doubled (List.replicate k true) =
    List.replicate (2 * k) true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change true :: true :: doubled (List.replicate k true) = _
    rw [ih, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      List.replicate_succ, List.replicate_succ]

private theorem doubled_unary (k : ℕ) : doubled (delimit (encUnary k)) = processorUnaryRun k := by
  rw [encUnary_apply, delimit_eq_doubled, doubled_append, doubled_true, doubled_true]
  change List.replicate (2 * (2 * k)) true ++ [true, false] =
    List.replicate (4 * k + 1) true ++ [false]
  rw [show 4 * k + 1 = 2 * (2 * k) + 1 by omega, List.replicate_add]
  simp only [List.replicate_one, List.append_assoc, List.cons_append, List.nil_append]

/-- Only the three unary parameters of the private processor prefix depend on the input width.
The signed program is literal, and each parameter is one true run with a false terminator. -/
theorem processorSlotPrefix_runs (program : Desc) (n : ℕ) :
    processorSlotPrefix program n = delimit (eDesc program) ++
      processorUnaryRun (headerWidth n) ++ processorUnaryRun n.sqrt ++
        processorUnaryRun (n / 8) := by
  simp only [processorSlotPrefix, processorChunkInput, eChunkInput_apply, eChunkInputFields,
    encProd_apply, encBits_apply, List.append_nil, doubled_append, doubled_unary,
    List.append_assoc]

/-- The framing occupies a constant number of bits per unary parameter unit. -/
theorem processorSlotPrefix_length (program : Desc) (n : ℕ) :
    (processorSlotPrefix program n).length = (delimit (eDesc program)).length +
      4 * (headerWidth n + n.sqrt + n / 8) + 6 := by
  rw [processorSlotPrefix_runs]
  simp only [processorUnaryRun, List.length_append, List.length_replicate, List.length_singleton]
  omega

end Cslib.WordRAM.RegisterTrace.Jobs
