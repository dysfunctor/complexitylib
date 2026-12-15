/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PairSweepLabels
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepLabels

/-!
# Unique complete labellings of the generated Boolean graph

The literal checks pin ignored operands and boundary fields to zero. The active
output boundary copies its receiving port to the exterior slot. With these
conditions, every circuit input has a unique assignment to all raw vertex ports,
including outputs and sources whose values do not flow to a later gate.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Jobs.CheckerPins

variable {n o : ℕ} (c : Circuit signature n o)
variable {L : Layout} (order : Fin L.count ≃ CircuitConsumer c) (rest : ℕ → ℕ)
variable (x : BitString n)

/-- In addition to the emitted pair and gate checks, an output boundary copies its
receiving bit to its exterior port and every ignored input, gate or output port is pinned zero. -/
structure CompleteChecks (bits : ℕ → Bool) extends CircuitChecks c L order rest x bits where
  /-- The middle input vertex field is unused. -/
  inputUnused : ∀ i : Fin n, bits (3 * i.val + 1) = false
  /-- Gate operand fields beyond the gate's arity are unused. -/
  gateUnused : ∀ (g : Fin c.size) (j : Fin 2),
    signature.Arity (c.program.lines g).op ≤ j.val → bits (3 * (n + g.val) + j.val) = false
  /-- The designated output field copies the receiving port. -/
  outputCopy : ∀ j : Fin o, Kind.copyBoundary.test
    (fun p => bits (3 * (n + c.size + j.val) + p.val)) = true
  /-- The last field of an output boundary is unused. -/
  outputUnused : ∀ j : Fin o, bits (3 * (n + c.size + j.val) + 2) = false

private theorem label_inputUnused (i : Fin n) : labels c order x (3 * i.val + 1) = false := by
  rw [labels_port c order x _ _ (by decide), portValue, dite_eq_left i.isLt]
  rfl

private theorem label_gateUnused (g : Fin c.size) (j : Fin 2)
    (hj : signature.Arity (c.program.lines g).op ≤ j.val) :
    labels c order x (3 * (n + g.val) + j.val) = false := by
  have hg := g.isLt
  rw [labels_port c order x _ _ (j.isLt.trans (by decide)), portValue, dite_eq_right (by omega),
    dite_eq_left (by omega), ite_eq_right (by have := j.isLt; omega)]
  simp only [Nat.add_sub_cancel_left, operandValue, dite_eq_right (Nat.not_lt_of_ge hj)]

private theorem label_outputPos (j : Fin o) (b : Fin 3) :
    labels c order x (3 * (n + c.size + j.val) + b.val) =
      if b.val = 2 then false else c.eval interpretation x j := by
  have hj := j.isLt
  rw [labels_port c order x _ _ b.isLt, portValue, dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left (by omega)]
  simp only [Nat.add_sub_cancel_left]

/-- The actual circuit trace labels every used port and satisfies the pinned zero fields. -/
theorem labels_complete (hW : L.wireCount = n + c.size + o) :
    CompleteChecks c order rest x (labels c order x) where
  toCircuitChecks := labels_check c order rest x hW
  inputUnused := label_inputUnused c order x
  gateUnused := label_gateUnused c order x
  outputCopy := fun j => by
    change (labels c order x (3 * (n + c.size + j.val) + 0) ==
      labels c order x (3 * (n + c.size + j.val) + 1)) = true
    have h₀ := label_outputPos c order x j 0
    have h₁ := label_outputPos c order x j 1
    rw [show labels c order x (3 * (n + c.size + j.val) + 0) = _ from h₀,
      show labels c order x (3 * (n + c.size + j.val) + 1) = _ from h₁]
    simp
  outputUnused := fun j => label_outputPos c order x j 2

variable {c order rest x}

private theorem CompleteChecks.output_pos {bits : ℕ → Bool}
    (h : CompleteChecks c order rest x bits) (j : Fin o) :
    bits (3 * (n + c.size + j.val) + 1) = c.eval interpretation x j := by
  have he := h.outputCopy j
  change (bits (3 * (n + c.size + j.val) + 0) ==
    bits (3 * (n + c.size + j.val) + 1)) = true at he
  exact (beq_iff_eq.mp he).symm.trans (h.toCircuitChecks.output_eq j)

private theorem CompleteChecks.gate_operand_eq {bits bits' : ℕ → Bool}
    (h : CompleteChecks c order rest x bits) (h' : CompleteChecks c order rest x bits')
    (g : Fin c.size) (a : Fin (signature.Arity (c.program.lines g).op)) :
    bits (circuitOwner c (.inl ⟨g, a⟩)) = bits' (circuitOwner c (.inl ⟨g, a⟩)) := by
  calc
    _ = bits (3 * circuitWire c (.inl ⟨g, a⟩) + 2) :=
      circuit_receiving_value c L order rest bits h.pairs h.junctions _
    _ = bits' (3 * circuitWire c (.inl ⟨g, a⟩) + 2) := by
      rw [← consumerWire_num, h.toCircuitChecks.wire_eq, h'.toCircuitChecks.wire_eq]
    _ = _ := (circuit_receiving_value c L order rest bits' h'.pairs h'.junctions _).symm

private theorem CompleteChecks.gate_low_eq {bits bits' : ℕ → Bool}
    (h : CompleteChecks c order rest x bits) (h' : CompleteChecks c order rest x bits')
    (g : Fin c.size) (j : Fin 2) :
    bits (3 * (n + g.val) + j.val) = bits' (3 * (n + g.val) + j.val) := by
  by_cases hj : j.val < signature.Arity (c.program.lines g).op
  · exact h.gate_operand_eq h' g ⟨j.val, hj⟩
  · exact (h.gateUnused g j (Nat.le_of_not_lt hj)).trans
      (h'.gateUnused g j (Nat.le_of_not_lt hj)).symm

private theorem CompleteChecks.junction_eq {bits bits' : ℕ → Bool}
    (h : CompleteChecks c order rest x bits) (h' : CompleteChecks c order rest x bits')
    (i : Fin L.count) (j : Fin 3) :
    bits (3 * (L.wireCount + i.val) + j.val) =
      bits' (3 * (L.wireCount + i.val) + j.val) := by
  have h₀ : bits (3 * (L.wireCount + i.val) + 0) =
      bits' (3 * (L.wireCount + i.val) + 0) :=
    (pair_bit_eq_trace c order rest x bits h.toCircuitChecks i 1).trans
      (pair_bit_eq_trace c order rest x bits' h'.toCircuitChecks i 1).symm
  fin_cases j
  · exact h₀
  · exact ((h.junctions i).1.symm.trans h₀).trans (h'.junctions i).1
  · exact ((h.junctions i).2.symm.trans h₀).trans (h'.junctions i).2

/-- For fixed exterior inputs, any two satisfying labels agree on every checked vertex port.
This includes output-copy slots and unpaired ports whose values are determined by the checks. -/
theorem CompleteChecks.port_eq {bits bits' : ℕ → Bool}
    (h : CompleteChecks c order rest x bits) (h' : CompleteChecks c order rest x bits')
    (hW : L.wireCount = n + c.size + o) (v : Fin (n + c.size + o + L.count)) (j : Fin 3) :
    bits (3 * v.val + j.val) = bits' (3 * v.val + j.val) := by
  have hv := v.isLt
  by_cases hin : v.val < n
  · let i : Fin n := ⟨v.val, hin⟩
    fin_cases j
    · exact (h.pinned i).trans (h'.pinned i).symm
    · exact (h.inputUnused i).trans (h'.inputUnused i).symm
    · exact (h.toCircuitChecks.wire_eq (.input i)).trans
        (h'.toCircuitChecks.wire_eq (.input i)).symm
  by_cases hg : v.val < n + c.size
  · let g : Fin c.size := ⟨v.val - n, by omega⟩
    have he : n + g.val = v.val := by dsimp only [g]; omega
    rw [← he]
    by_cases hj : j.val < 2
    · exact h.gate_low_eq h' g ⟨j.val, hj⟩
    · have hj' : j.val = 2 := by have := j.isLt; omega
      rw [hj']
      exact (h.toCircuitChecks.wire_eq (.gate g)).trans
        (h'.toCircuitChecks.wire_eq (.gate g)).symm
  by_cases ho : v.val < n + c.size + o
  · let out : Fin o := ⟨v.val - (n + c.size), by omega⟩
    have he : n + c.size + out.val = v.val := by dsimp only [out]; omega
    rw [← he]
    fin_cases j
    · exact (h.toCircuitChecks.output_eq out).trans (h'.toCircuitChecks.output_eq out).symm
    · exact (h.output_pos out).trans (h'.output_pos out).symm
    · exact (h.outputUnused out).trans (h'.outputUnused out).symm
  · let i : Fin L.count := ⟨v.val - (n + c.size + o), by omega⟩
    have he : L.wireCount + i.val = v.val := by dsimp only [i]; omega
    rw [← he]
    exact h.junction_eq h' i j

/-- Each fixed circuit input admits exactly one complete labelling, even when the graph has
unused operands or a wire with no consumers. -/
theorem existsUnique_completeLabels (hW : L.wireCount = n + c.size + o) :
    ∃! a : Fin (n + c.size + o + L.count) → BitString 3, ∃ bits,
      CompleteChecks c order rest x bits ∧ a = fun v j => bits (3 * v.val + j.val) := by
  let a : Fin (n + c.size + o + L.count) → BitString 3 :=
    fun v j => labels c order x (3 * v.val + j.val)
  refine ⟨a, ⟨_, labels_complete c order rest x hW, rfl⟩, ?_⟩
  rintro b ⟨bits, h, rfl⟩
  funext v j
  exact h.port_eq (labels_complete c order rest x hW) hW v j

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
