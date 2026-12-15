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

/-- On any accepted labelling of the emitted graph, each installed command bit comes from its
actual designated output receiver in that graph. -/
theorem graph_command_word (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t)))
    (L : Layout) (rest : ℕ → ℕ) (bits : ℕ → Bool)
    (order : Fin L.count ≃
      CircuitConsumer (graphCircuit emit addr sel cmp family alu w p t s advice))
    (h : CircuitChecks (graphCircuit emit addr sel cmp family alu w p t s advice) L order rest
      (graphInput s xs y) bits)
    (i : Fin t) (j : Fin 3) :
    bits (circuitOwner (graphCircuit emit addr sel cmp family alu w p t s advice)
      (.inr (physicalCommandIndex r w t i j))) =
      physicalOutputs emit addr sel cmp family alu w p t s advice xs y
        (physicalCommandIndex r w t i j) := by
  rw [physicalOutputs_eq_graphCircuit]
  exact h.output_eq _

/-- Graph-selected command wires feed the same fixed native installer, checked stream
writer and ordered private input readback on an accepted public path. -/
theorem observed_pipeline_of_graph (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ)
    (s : Registers r) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t)))
    (L : Layout) (rest : ℕ → ℕ) (bits : ℕ → Bool)
    (order : Fin L.count ≃
      CircuitConsumer (graphCircuit emit addr sel cmp family alu w p t s advice))
    (hgraph : CircuitChecks (graphCircuit emit addr sel cmp family alu w p t s advice) L order rest
      (graphInput s xs y) bits)
    (z : JobPath r) (hz : observed emit addr sel cmp family alu w p t s advice xs y = some z)
    (n output input base : ℕ) (m : ℕ → ℕ) (dst : Fin 23) (js : List (List Bool))
    (hn : 4096 ≤ n) (hwidth : Fits w n.sqrt)
    (hsep : commandSource r w t output + t * outputWidth w ≤ input)
    (hsep' : input + 2 * t ≤ base)
    (hfit : Fits w (base + max ((t + 2) * (n / 8) + 1) (StreamPipeline.bitCount w n t)))
    (hbits : ∀ (i : Fin t) (j : Fin 3),
      m (output + (physicalCommandIndex r w t i j).val) = (bits
        (circuitOwner (graphCircuit emit addr sel cmp family alu w p t s advice)
          (.inr (physicalCommandIndex r w t i j)))).toNat)
    (hzero : ∀ a, base ≤ a → m a = 0) (ha : z.accepted n.sqrt = some js) :
    ∃ result : Data 40, ExecWithin w (StreamPipeline.code dst)
      (StreamPipeline.initial w n (commandSource r w t output) (outputWidth w) input base t m)
      result ((16 * w + 54) * t + 5 * (n / 8) + 10) ∧
      result.regs (StreamPipeline.writeBank dst) = 1 ∧
      ∀ i : Fin (StreamPipeline.bitCount w n t),
        result.mem (base + i.val) = (writer w n t js i).toNat ∧
        ∃ loaded : Data 5, Exec w (.op (.load FinalRead.ReadReg.word FinalRead.ReadReg.cursor) :
              Code .exact 5)
            (FinalRead.afterReads i.val (FinalRead.initial base (StreamPipeline.bitCount w n t)
              result.mem)) loaded 1 ∧
          loaded.regs FinalRead.ReadReg.word = (writer w n t js i).toNat := by
  apply observed_pipeline emit addr sel cmp family alu w p t s advice xs y z hz n output input
    base m dst js hn hwidth hsep hsep' hfit _ hzero ha
  intro i j
  rw [hbits i j, graph_command_word emit addr sel cmp family alu w p t s advice xs y
    L rest bits order hgraph]

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
