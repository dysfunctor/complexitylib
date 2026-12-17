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
# The vertex layout and kinds of the checker pin graph

Input, gate, designated output and fan-out junction vertices occupy consecutive
regions. Gate vertices carry the De Morgan operation of their gate, and the other
regions carry fixed kinds.

* `Layout`, `circuitLayout`: the regions of the canonical graph of a circuit.
* `circuitKind`: the kind of each vertex of the canonical graph.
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
