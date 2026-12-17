/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Broadcast.PolyTime
public import CslibFrontier.Computability.WordRAM.Trace.AdjacentRowCode
import all CslibFrontier.Computability.WordRAM.Trace.AdjacentRowCode
import all CslibFrontier.Computability.Circuit.Boolean.Broadcast.PolyTime
import all CslibFrontier.Computability.Circuit.Encoding.Combinators

/-!
# Exact source seeding and incoming links of the original broadcast circuit
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BroadcastNative

open Circuits Circuits.Boolean broadcastCircuit
open Probe.AdjacentCode

/-- The source pair negates its record's tag and gates that bit's value. -/
def sourcePair (frontier tag value : ℕ) : List (Circuits.Boolean.Op × List ℕ) :=
  [(.not, [tag]), (.and, [frontier, value])]

private def sourceTerm {n : ℕ} (tag value : Fin n) : Formula signature n :=
  (Formula.input tag).not.and (Formula.input value)

private theorem sourceTerm_compile {n : ℕ} (tag value : Fin n) (offset : ℕ) :
    compile (sourceTerm tag value) offset =
      ⟨sourcePair (n + offset) tag.val value.val, n + offset + 1⟩ := by
  change compile (Formula.gate₂ .and (by decide) (Formula.input tag).not (Formula.input value))
    offset = _
  rw [compile_binary, compile_not, compile_input, compile_input]
  simp [binary, negate, sourcePair, Probe.AdjacentCode.input]

private theorem sourceTerm_code {n : ℕ} (tag value : Fin n) :
    (sourceTerm tag value).toCircuit.code =
      (sourcePair n tag.val value.val, [n + 1]) := by
  have h := sourceTerm_compile tag value 0
  have hShift : Circuit.shiftCodeWire n 0 = id := by
    funext a
    by_cases ha : a < n <;> simp [Circuit.shiftCodeWire, ha]
  have hG := congrArg Fragment.gates h
  have hO := congrArg Fragment.output h
  simp only [compile, codeFragment, Circuit.shiftCode, hShift, List.map_id, Nat.add_zero] at hG hO
  apply Prod.ext hG
  have hlen : (sourceTerm tag value).toCircuit.code.2.length = 1 := by
    simp only [Circuit.code, List.length_ofFn]
  rcases he : (sourceTerm tag value).toCircuit.code.2 with _ | ⟨v, _ | ⟨v', vs⟩⟩
  · simp [he] at hlen
  · simpa [he] using hO
  · simp [he] at hlen

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BroadcastNative
