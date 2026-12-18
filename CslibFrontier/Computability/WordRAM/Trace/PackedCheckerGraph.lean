/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
public import CslibFrontier.Computability.WordRAM.Trace.CompleteGraphLabels

/-!
# Canonical circuit graph checks in vertex order

Each input, gate, output and fan-out junction contributes one record with three numbered pins.
The exterior pins fix input values and unused fields. Together with the emitted pairs, the
record tests are equivalent to the complete graph labelling conditions.

## Main results

* `checkerRecords_iff` relates the local labels to all three graph conditions.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Jobs.CheckerPins

variable {n o : ℕ} (c : Circuit signature n o)

/-- The native canonical order has one input, gate and output vertex each, followed by
one junction per consumer. Each record refers to its three raw ports. -/
@[expose] def checkerRecords : List (Kind × (Fin 3 → ℕ)) :=
  List.ofFn fun v : Fin (n + c.size + o + (orderedConsumers c).length) =>
    (circuitKind c v, fun j => 3 * v.val + j.val)

/-- The checker records have exactly the number of vertices in the emitted graph. -/
theorem checkerRecords_length :
    (checkerRecords c).length = n + c.size + o + (orderedConsumers c).length :=
  List.length_ofFn

/-- Input pins and ignored fields of the canonical graph. Other exterior fields are
determined by their local checker and remain available as output wires. -/
structure ExteriorPins (x : BitString n) (bits : ℕ → Bool) : Prop where
  /-- The first field of every input vertex carries its exterior bit. -/
  pinned : ∀ i : Fin n, bits (3 * i.val) = x i
  /-- The middle input field is ignored and pinned false. -/
  inputUnused : ∀ i : Fin n, bits (3 * i.val + 1) = false
  /-- An operand field beyond the actual gate arity is pinned false. -/
  gateUnused : ∀ (g : Fin c.size) (j : Fin 2),
    signature.Arity (c.program.lines g).op ≤ j.val → bits (3 * (n + g.val) + j.val) = false
  /-- The third field of an output vertex is ignored and pinned false. -/
  outputUnused : ∀ j : Fin o, bits (3 * (n + c.size + j.val) + 2) = false

private theorem kind_input (i : Fin n) :
    circuitKind c ⟨i.val, by
      have := i.isLt
      change i.val < n + c.size + o + (orderedConsumers c).length
      omega⟩ = .copyOutput := by
  simp only [circuitKind, i.isLt, dite_true]

private theorem kind_gate (g : Fin c.size) :
    circuitKind c ⟨n + g.val, by
      have := g.isLt
      change n + g.val < n + c.size + o + (orderedConsumers c).length
      omega⟩ = Kind.gate (c.program.lines g).op := by
  have hg := g.isLt
  simp [circuitKind, show ¬ n + g.val < n by omega, show n + g.val < n + c.size by omega]

private theorem kind_output (j : Fin o) :
    circuitKind c ⟨n + c.size + j.val, by
      have := j.isLt
      change n + c.size + j.val < n + c.size + o + (orderedConsumers c).length
      omega⟩ = .copyBoundary := by
  have hj := j.isLt
  simp only [circuitKind, dite_eq_right (by omega : ¬ n + c.size + j.val < n),
    dite_eq_right (by omega : ¬ n + c.size + j.val < n + c.size),
    ite_eq_left (by omega : n + c.size + j.val < n + c.size + o)]

private theorem kind_junction (i : Fin (orderedConsumers c).length) :
    circuitKind c ⟨n + c.size + o + i.val, by
      have := i.isLt
      change n + c.size + o + i.val < n + c.size + o + (orderedConsumers c).length
      omega⟩ = .junction := by
  simp only [circuitKind,
    dite_eq_right (by omega : ¬ n + c.size + o + i.val < n),
    dite_eq_right (by omega : ¬ n + c.size + o + i.val < n + c.size),
    ite_eq_right (by omega : ¬ n + c.size + o + i.val < n + c.size + o)]

/-- Checking the literal packed records and imposing the exact pair equalities and exterior
pins is equivalent to a complete accepting graph labelling. -/
theorem checkerRecords_iff (base : ℕ) (rest : ℕ → ℕ)
    (x : BitString n) (bits : ℕ → Bool) :
    let L := consumerLayout c base
    let order := consumerOrder c
    CompleteChecks (L := L) c order rest x bits ↔
      PairRelations L (circuitConsumerMemory c L order rest) bits ∧ ExteriorPins c x bits ∧
        (checkerRecords c).all (fun r => r.1.test (bits ∘ r.2)) = true := by
  let L := consumerLayout c base
  let order := consumerOrder c
  let N := (n + c.size + o + (orderedConsumers c).length)
  let test (v : Fin N) := (circuitKind c v).test
    (fun j => bits (3 * v.val + j.val))
  have hall : (checkerRecords c).all (fun r => r.1.test (bits ∘ r.2)) = true
      ↔ ∀ v, test v = true := by
    rw [List.all_eq_true]
    constructor
    · intro h v
      exact h _ (List.mem_ofFn.mpr ⟨v, rfl⟩)
    · intro h r hr
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
      exact h v
  have hinput (i : Fin n) :
      test ⟨i.val, by have := i.isLt; change i.val < n + c.size + o + L.count; omega⟩ =
        Kind.copyOutput.test (fun j => bits (3 * i.val + j.val)) := by
    unfold test
    rw [kind_input]
  have hgate (g : Fin c.size) :
      test ⟨n + g.val, by have := g.isLt; change n + g.val < n + c.size + o + L.count; omega⟩ =
        (Kind.gate (c.program.lines g).op).test (fun j => bits (3 * (n + g.val) + j.val)) := by
    unfold test
    rw [kind_gate]
  have hout (j : Fin o) :
      test ⟨n + c.size + j.val, by
        have := j.isLt
        change n + c.size + j.val < n + c.size + o + L.count
        omega⟩ =
        Kind.copyBoundary.test (fun k => bits (3 * (n + c.size + j.val) + k.val)) := by
    unfold test
    rw [kind_output]
  have hjunc (i : Fin L.count) :
      test ⟨n + c.size + o + i.val, by
        have := i.isLt
        change n + c.size + o + i.val < n + c.size + o + L.count
        omega⟩ =
        Kind.junction.test (fun j => bits (3 * (L.wireCount + i.val) + j.val)) := by
    unfold test
    rw [kind_junction c (show Fin (orderedConsumers c).length from i)]
    rfl
  change CompleteChecks (L := L) c order rest x bits ↔
    PairRelations L (circuitConsumerMemory c L order rest) bits ∧ ExteriorPins c x bits ∧ _
  rw [hall]
  constructor
  · intro h
    refine ⟨h.pairs, ⟨h.pinned, h.inputUnused, h.gateUnused, h.outputUnused⟩, ?_⟩
    intro v
    have hv : v.val < n + c.size + o + L.count := v.isLt
    by_cases hi : v.val < n
    · exact (hinput ⟨v.val, hi⟩).trans (h.inputs ⟨v.val, hi⟩)
    by_cases hg : v.val < n + c.size
    · let g : Fin c.size := ⟨v.val - n, by omega⟩
      have hv' : v.val = n + g.val := by dsimp only [g]; omega
      have heq : v = (⟨n + g.val, by rw [← hv']; exact v.isLt⟩ : Fin N) := Fin.ext hv'
      rw [heq]
      exact (hgate g).trans (h.gates g)
    by_cases ho : v.val < n + c.size + o
    · let j : Fin o := ⟨v.val - (n + c.size), by omega⟩
      have hv' : v.val = n + c.size + j.val := by dsimp only [j]; omega
      have heq : v = (⟨n + c.size + j.val, by rw [← hv']; exact v.isLt⟩ : Fin N) := Fin.ext hv'
      rw [heq]
      exact (hout j).trans (h.outputCopy j)
    · let i : Fin L.count := ⟨v.val - (n + c.size + o), by omega⟩
      have hv' : v.val = n + c.size + o + i.val := by dsimp only [i]; omega
      have hj : Kind.junction.test (fun j => bits (3 * (L.wireCount + i.val) + j.val)) =
          true := by
        change ((bits (3 * (L.wireCount + i.val)) ==
          bits (3 * (L.wireCount + i.val) + 1)) &&
          (bits (3 * (L.wireCount + i.val)) ==
            bits (3 * (L.wireCount + i.val) + 2))) = true
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
        exact h.junctions i
      have heq : v = (⟨n + c.size + o + i.val, by rw [← hv']; exact v.isLt⟩ : Fin N) :=
        Fin.ext hv'
      rw [heq]
      exact (hjunc i).trans hj
  · rintro ⟨hp, hpin, hc⟩
    refine ⟨⟨hp, ?_, hpin.pinned, ?_, ?_⟩, hpin.inputUnused, hpin.gateUnused,
      fun j => (hout j).symm.trans (hc _), hpin.outputUnused⟩
    · apply junctions_of_checker L bits
      intro i
      exact (hjunc i).symm.trans (hc _)
    · intro i
      exact (hinput i).symm.trans (hc _)
    · intro g
      exact (hgate g).symm.trans (hc _)

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
