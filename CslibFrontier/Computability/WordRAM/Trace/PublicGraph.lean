/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PairSweepSemantics
public import CslibFrontier.Computability.WordRAM.Trace.PublicStreamPipeline
import all CslibFrontier.Computability.WordRAM.Trace.PublicStream

/-!
# Graph-selected command wires feed the fixed public stream program

The checked public circuit designates exactly the physical job command wires.
An accepted labelling of its generated graph therefore supplies the exact bits
for the native installer, checked writer and final ordered private stream reads.

* `graph_command_word`: the designated graph receiver holds the retained circuit command bit.
* `observed_pipeline_of_graph`: the fixed native stream program accepts and reads the reserved
  private input words for that checked public witness.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean BinaryChoice Jobs Jobs.Writer PublicControl RowAdjacency
open PublicWiring PublicBuses OutputBuses PublicClock EventOutput PairSweep

/-- The checked public circuit whose actual gate arguments and designated outputs supply
the graph consumer rows. -/
def graphCircuit (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) :
    Circuit signature (clockWidth (rowWidth r (busWidth r w s.pc t)) (w + 1) t)
      (t * ((r + 2) * 1) + t * outputWidth w + 1) :=
  let k := busWidth r w s.pc t
  EventOutput.checkMemory advice
    (EventOutput.circuitry emit addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p)

/-- Pinned public state bits and the witnessed row and slot bits of the checked circuit. -/
def graphInput {r w t : ℕ} (s : Registers r) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) :
    BitString (clockWidth (rowWidth r (busWidth r w s.pc t)) (w + 1) t) :=
  Fin.append (Fin.append (packedRow (initialRow (busWidth r w s.pc t) s)) y) (slotBits xs)

/-- The graph's designated output wires are exactly the retained public buses and memory verdict. -/
theorem physicalOutputs_eq_graphCircuit (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ)
    (s : Registers r) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) :
    physicalOutputs emit addr sel cmp family alu w p t s advice xs y =
      (graphCircuit emit addr sel cmp family alu w p t s advice).eval interpretation
        (graphInput s xs y) := by
  unfold physicalOutputs graphCircuit graphInput
  rfl

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
