/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PackedCheckerGraph
public import CslibFrontier.Computability.WordRAM.Trace.PackedAddress
public import CslibFrontier.Computability.WordRAM.Trace.ChunkProcessor
import all CslibFrontier.Computability.WordRAM.Trace.PairSweep
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepCircuit
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepMatching
import all CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
import Mathlib.Tactic.FinCases

/-!
# Exterior connections from packed checker outputs to private chunks

The second incidence of a circuit output is disjoint from the internal pairs.
The private chunk link joins precisely that checker slot to its physical payload
input, with bounds in the adjoining processor rectangles.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Jobs Jobs.CheckerPins
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped Nat

variable {n o : ℕ} (c : Circuit signature n o)

/-- Designated outputs use the second physical incidence of their boundary vertex. -/
def outputVertex (j : Fin o) (base : ℕ) : Fin ((consumerLayout c base).wireCount +
    (consumerLayout c base).count) :=
  ⟨n + c.size + j.val, by
    have hj := j.isLt
    change n + c.size + j.val < n + c.size + o + (orderedConsumers c).length
    omega⟩

/-- The literal endpoints of one link between checker and private processor words. -/
structure ExteriorLink where
  /-- Ordinal of the checker processor. -/
  sourceProcessor : ℕ
  /-- Bit slot of the checker exterior copy. -/
  sourceSlot : ℕ
  /-- Ordinal of the private processor in the full processor array. -/
  privateProcessor : ℕ
  /-- Bit slot of the private raw payload. -/
  privateSlot : ℕ

/-- A checked readback output links one exact checker incidence to one exact payload slot
of a private processor. Private processor ordinals follow the checker words. -/
def exteriorLink (checker processor : Desc) (width base : ℕ) (hn : 24 ≤ width)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width) (j : Fin o)
    (chunk : ℕ) (bit : Fin (width / 8)) : ExteriorLink :=
  let V := (consumerLayout c base).wireCount + (consumerLayout c base).count
  let p := packedIncidenceSlot checker width V hn hh (outputVertex c j base, 1)
  ⟨p.1.val, p.2.val, V ⌈/⌉ (width / 24) + chunk, processorSlotAddress processor width bit⟩

/-- Link source and destination are in different processor regions, and the bit indices
fit the actual checker and private words. -/
theorem exteriorLink_bounds (checker processor : Desc) (width base count : ℕ)
    (hn : 4096 ≤ width) (hc : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (hp : 16 * (eDesc processor).length + 64 ≤ width)
    (j : Fin o) (chunk : Fin count) (bit : Fin (width / 8)) :
    let V := (consumerLayout c base).wireCount + (consumerLayout c base).count
    let rooms := V ⌈/⌉ (width / 24)
    let link := exteriorLink c checker processor width base (by omega) hc j chunk.val bit
    link.sourceProcessor < rooms ∧ rooms ≤ link.privateProcessor ∧
      link.privateProcessor < rooms + count ∧ link.sourceSlot < width ∧
      link.privateSlot < width := by
  let V := (consumerLayout c base).wireCount + (consumerLayout c base).count
  let slot := packedIncidenceSlot checker width V (by omega) hc (outputVertex c j base, 1)
  exact ⟨slot.1.isLt, Nat.le_add_right .., Nat.add_lt_add_left chunk.isLt _, slot.2.isLt,
    processorSlotAddress_lt processor width hn hp bit⟩

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
