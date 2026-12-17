/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CheckerPins
public import CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
import all CslibFrontier.Computability.WordRAM.Trace.CheckerPins
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.CountingLoop

/-!
# The native checker pin program generates its own graph opcode tape

Input, gate, designated output and fan-out junction vertices occupy consecutive
regions. The native control copies literal De Morgan operation words in the gate
region and selects the fixed kinds elsewhere. It then places all checker pins.

* `circuit_tag`: the generated opcode is the exact kind of the canonical graph vertex.
* `circuitCode_exec`: the fixed native program writes every physical checker pin
  in at most 136 ticks per original or junction vertex plus four.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins.TagTape

/-- A native tag tape consists of input, gate, output and fan-out junction vertices in order. -/
structure Layout where
  /-- Source of the literal gate operation words. -/
  gateSource : ℕ
  /-- Destination of all vertex opcodes. -/
  target : ℕ
  /-- Number of input vertices. -/
  inputs : ℕ
  /-- Number of gate vertices. -/
  gates : ℕ
  /-- Number of designated output vertices. -/
  outputs : ℕ
  /-- Number of fan-out junctions. -/
  junctions : ℕ

/-- Index of the first output vertex. -/
def Layout.firstOutput (L : Layout) : ℕ := L.inputs + L.gates

/-- Index of the first junction vertex. -/
def Layout.firstJunction (L : Layout) : ℕ := L.firstOutput + L.outputs

/-- Number of literal vertex opcodes. -/
def Layout.count (L : Layout) : ℕ := L.firstJunction + L.junctions

open Circuits Circuits.Boolean
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

/-- Canonical graph order places all actual circuit vertices before their fan-out junctions. -/
def circuitLayout {n o : ℕ} (c : Circuit signature n o) (gateSource target : ℕ) : Layout :=
  ⟨gateSource, target, n, c.size, o, (orderedConsumers c).length⟩

/-- The literal check at each vertex of the canonical public circuit graph. -/
def circuitKind {n o : ℕ} (c : Circuit signature n o) (gateSource target : ℕ)
    (i : Fin (circuitLayout c gateSource target).count) : Kind :=
  if hi : i.val < n then .copyOutput
  else if hg : i.val < n + c.size then
    Kind.gate (c.program.lines ⟨i.val - n, by omega⟩).op
  else if i.val < n + c.size + o then .copyBoundary else .junction

end Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins.TagTape
