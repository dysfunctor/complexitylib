/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
import all CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
public import CslibFrontier.Computability.WordRAM.Trace.ConsumerIngress
import all CslibFrontier.Computability.WordRAM.Trace.PackedPinRecord
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepCircuit

/-!
# The address plan of the native packed public graph

The native graph program emits physical pair endpoints and then writes the checker pins.
Their destination spans are consecutive and disjoint.

* `NativeLayout`, `nativeLayout`: the addresses of the source tapes and native work regions,
  in their allocation order.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Jobs.CheckerPins ConsumerIngress
open scoped Nat

variable {inputs outputs : ℕ} (c : Circuit signature inputs outputs)

/-- Addresses of the source tapes and native work regions, in their allocation order. -/
structure NativeLayout where
  /-- Padded source rows, starting at the address supplied by the caller. -/
  rows : ℕ
  /-- Literal gate operations, immediately after the source rows. -/
  opcodes : ℕ
  /-- Ordered consumers and the intermediate matching work regions. -/
  consumers : ℕ
  /-- Packed endpoint tape, immediately after the raw endpoint tape. -/
  pairs : ℕ
  /-- Canonical vertex opcodes, immediately after the packed endpoint tape. -/
  tags : ℕ
  /-- Packed checker words, immediately after the vertex opcodes. -/
  pins : ℕ

/-- The fixed address plan for the graph of a standard Boolean circuit. -/
def nativeLayout (base : ℕ) : NativeLayout :=
  let opcodes := base + 3 * (c.size + outputs)
  let consumers := opcodes + c.size
  let pairs := packedPairBase c consumers
  let tags := pairs + 8 * (consumerLayout c consumers).count
  let pins := tags + (inputs + c.size + outputs + (orderedConsumers c).length)
  ⟨base, opcodes, consumers, pairs, tags, pins⟩

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
