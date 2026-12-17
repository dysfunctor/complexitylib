/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobEmission
public import CslibFrontier.Computability.WordRAM.Trace.RecordGeneration

/-!
# Native public issue of a packed word

A fixed loop sends the high bit first through actual append-bit instructions.
It can be placed inside a larger public program and returns to the supplied
continuation without reading or writing private-job memory.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.WordEmitter

open Circuits Circuits.Boolean BitonicSort

/-- A block's instruction lookup in an enclosing public program. -/
def Installed {r : ℕ} (p : List (Instruction .exact r)) (pc : ℕ)
    (block : List (Instruction .exact r)) : Prop :=
  ∀ j : Fin block.length, p[pc + j.val]? = block[j.val]?

/-- Literal concatenation installs the block at the end of the prefix. -/
theorem installed_append {r : ℕ} (pre block post : List (Instruction .exact r)) :
    Installed (pre ++ block ++ post) pre.length block := by
  intro j
  rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by omega)]
  simp

/-- Add the delimiter's one-bit tag before every bit of the payload. The caller
emits the single false terminator after all constituent fields have been sent. -/
def tagBits (bits : List Bool) : List Bool := bits.flatMap fun b => [true, b]

/-- The stream before the final terminator, with optional one-bit tags. -/
def stream (tagged : Bool) (bits : List Bool) : List Bool :=
  if tagged then tagBits bits else bits

theorem stream_append (tagged : Bool) (xs ys : List Bool) :
    stream tagged (xs ++ ys) = stream tagged xs ++ stream tagged ys := by
  cases tagged <;> simp [stream, tagBits]

/-- Bits in native issue order, also for a partial word. -/
def digits (value bits : ℕ) : List Bool := List.ofFn fun j : Fin bits => value.testBit j.rev

/-- A complete word's stream has precisely the physical big-endian memory format. -/
theorem digits_highBits {v w : ℕ} (hv : Fits w v) :
    digits v w = List.ofFn (BitString.highBits w v) := by
  unfold digits
  congr 1
  funext j
  exact (BitString.highBits_apply_testBit hv j).symm

end Cslib.WordRAM.RegisterTrace.Jobs.WordEmitter
