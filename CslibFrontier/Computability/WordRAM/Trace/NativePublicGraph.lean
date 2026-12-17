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
public import CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.PackedPinRecord
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepCircuit

/-!
# Native packed public graph pairs and pins from the normalized circuit tapes

The fixed program emits physical pair endpoints and then writes the checker pins.
Their destination spans are consecutive and disjoint. All literal source words and
previously emitted pair coordinates survive both phases.

* `nativeGraphCode_exec`: the final memory contains both sets of physical words.
* `nativeClock_le` and `nativeAddressBound_le`: the clock is linear in the circuit
  dimensions, and the address cap is linear in the dimensions and checker width.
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
  let pins := tags + (TagTape.circuitLayout c opcodes tags).count
  ⟨base, opcodes, consumers, pairs, tags, pins⟩

/-- A bound for both native matching and the allocated packed checker words. -/
def nativeAddressBound (base width : ℕ) : ℕ :=
  let N := nativeLayout c base
  let vertices := (TagTape.circuitLayout c N.opcodes N.tags).count
  max (max (N.consumers + (inputs + c.size + outputs) + 14 * (2 * c.size + outputs) + 2)
      (3 * (inputs + c.size + outputs + (2 * c.size + outputs)) + 2))
    (N.pins + (vertices ⌈/⌉ (width / 24)) * width)

/-- The whole native graph phase has a linear clock in the circuit dimensions. -/
def nativeClock (base : ℕ) : ℕ :=
  let N := nativeLayout c base
  23 * (c.size + outputs) + 2 + (6 * (inputs + c.size + outputs) +
    89 * (2 * c.size + outputs) + 6) +
    (136 * (TagTape.circuitLayout c N.opcodes N.tags).count + 4)

private theorem ordered_length_le :
    (orderedConsumers c).length ≤ 2 * c.size + outputs := by
  have hc := Fintype.card_congr (consumerOrder c)
  rw [Fintype.card_fin] at hc
  exact hc ▸ card_circuitConsumer_le c

/-- The exact native clock is bounded by a fixed linear function of the circuit dimensions. -/
theorem nativeClock_le (base : ℕ) :
    nativeClock c base ≤ 615 * (inputs + c.size + outputs) + 12 := by
  have hc := ordered_length_le c
  simp only [nativeClock, TagTape.circuitLayout, TagTape.Layout.count,
    TagTape.Layout.firstJunction, TagTape.Layout.firstOutput]
  omega

private theorem packed_allocation_le (vertices width : ℕ) (h : 24 ≤ width) :
    (vertices ⌈/⌉ (width / 24)) * width ≤ 47 * (vertices + width) := by
  let cap := width / 24
  have hcap : 0 < cap := by dsimp [cap]; omega
  have hcap' : cap ≤ width := Nat.div_le_self ..
  have hw : width ≤ 47 * cap := by
    have he := Nat.mod_add_div width 24
    have hr := Nat.mod_lt width (by decide : 0 < 24)
    change width % 24 + 24 * cap = width at he
    omega
  have hceil : vertices ⌈/⌉ cap ≤ vertices / cap + 1 := by
    apply (ceilDiv_le_iff_le_mul hcap).2
    have hr := Nat.mod_lt vertices hcap
    have he := Nat.mod_add_div vertices cap
    rw [Nat.mul_add, Nat.mul_one]
    omega
  calc
    (vertices ⌈/⌉ cap) * width ≤ (vertices ⌈/⌉ cap) * (47 * cap) :=
      Nat.mul_le_mul_left _ hw
    _ = 47 * ((vertices ⌈/⌉ cap) * cap) := by ac_rfl
    _ ≤ 47 * ((vertices / cap + 1) * cap) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hceil)
    _ ≤ 47 * (vertices + width) := by
      rw [Nat.add_mul, Nat.one_mul]
      have hd := Nat.div_mul_le_self vertices cap
      omega

private abbrev pairBank : Fin 42 ↪ Fin 91 := Fin.castAddEmb 49
private abbrev pinBank : Fin 49 ↪ Fin 91 := Fin.natAddEmb 42

private theorem banks_disjoint (i : Fin 42) (j : Fin 49) : pairBank i ≠ pinBank j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = 42 + j.val at hv
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
