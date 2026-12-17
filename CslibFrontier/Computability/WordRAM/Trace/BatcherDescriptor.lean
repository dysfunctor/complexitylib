/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import all CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepCircuit
public import CslibFrontier.Computability.Circuit.Boolean.Sorting.LayerEncoding
import CslibFrontier.Computability.Circuit.Boolean.Comparison.KeyEncoding
import all CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Normalized native gate rows for a Batcher layer

Each physical pair uses the same local compare-exchange template. The native
relocator emits its exact slice of the layer with the two gathered input rows
and the gate frontier for that slice.

## References

* [Batcher, *Sorting Networks and Their Applications*][Batcher1968]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation

open Circuits Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime
open bitonicLayerCircuit

/-- The actual local compare-exchange template used by the traced Batcher layer. -/
def comparator {k r : ℕ} (key : Fin k → Fin r) (up : Bool) :
    Circuit signature (r + r) (2 + (r + r)) :=
  bitonicSortTraceCircuit.pair
    (Formula.lexLt (Fin.natAdd r ∘ key) (Fin.castAdd r ∘ key)).toCircuit up

private theorem concat_index {α β : Type*} (xs : List α) (f : α → List β) (s : ℕ)
    (h : ∀ x ∈ xs, (f x).length = s) (i : ℕ) (hi : i < xs.length) (j : ℕ) (hj : j < s) :
    (xs.flatMap f)[i * s + j]? = (f xs[i])[j]? := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hi
    | cons a as =>
      rw [List.flatMap_cons, Nat.zero_mul, Nat.zero_add]
      apply List.getElem?_append_left
      rwa [h a List.mem_cons_self]
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons a as =>
      have he := h a List.mem_cons_self
      have ht (b : α) (hb : b ∈ as) := h b (List.mem_cons_of_mem _ hb)
      have hh : (i + 1) * s + j = s + (i * s + j) := by rw [Nat.add_mul]; omega
      rw [List.flatMap_cons, hh, List.getElem?_append_right (by omega), he,
        Nat.add_sub_cancel_left, List.getElem_cons_succ]
      exact ih as ht (by simpa using hi)

private theorem layer_size {k r : ℕ} (key : Fin k → Fin r) (n : ℕ) (up : Bool) :
    (bitonicSortTraceCircuit.layer key n up).size = n * (comparator key up).size := by
  simp [bitonicSortTraceCircuit.layer, comparator]

private abbrev feedBank : Fin 10 ↪ Fin 27 := Fin.castAddEmb 17
private abbrev gateBank : Fin 17 ↪ Fin 27 := Fin.natAddEmb 10

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation
