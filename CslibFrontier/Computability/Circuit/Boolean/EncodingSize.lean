/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Simulation
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.GCongr

/-!
# Bounding the complete binary encoding of a circuit

A circuit's typed wires bound every binary reference by its input and gate counts. This gives a
polynomial bound on its complete serialized code, including gate tags, outputs and framing.
It is useful for certifying circuit-construction loops whose intermediate circuits have bounded
size, without making a claim about the complexity of the functions those circuits compute.

## Main results

* `Cslib.Circuits.Program.cost_length_le_length_encList`: the gate-list encoding bounds the sum of
  operation encoding lengths over an arbitrary signature.
* `Cslib.Circuits.Boolean.length_encList_encNat_wires_le`: a list of `k` wires, each of whose
  encoded references has length at most `L`, encodes in length at most `k * (2 * L + 1)`; shared by
  every basis whose code lists wires.
* `Cslib.Circuits.Circuit.length_encCode_le_of_arity_le`,
  `Cslib.Circuits.Circuit.length_encCircuit_le_of_arity_le`: serialized code and circuit length
  bounds for any signature with bounded gate arity and operation encoding length.
* `Cslib.Circuits.Boolean.length_encList_encGate_le`: a gate-list length bound parameterized by a
  uniform bound on encoded wire references.
* `Cslib.Circuits.Boolean.length_encCode_le`: a bound in the input, output and gate counts.
-/

public section

namespace Cslib.Circuits

open Turing.MultiTapeTM

/-- The encoded gate list is at least as long as its encoded operations together. -/
theorem Program.cost_length_le_length_encList {σ : Signature} (encOp : σ.Op ↪ List Bool)
    {n g : ℕ} (p : Program σ n g) :
    p.cost (fun op => (encOp op).length) ≤ (encList (Circuit.encGate encOp) p.code).length := by
  induction p with
  | empty => simp
  | gate p line ih =>
    rw [Program.cost_gate, Program.code_gate, encList_append, List.length_append]
    have h : (encOp line.op).length ≤ (encList (Circuit.encGate encOp) [line.code]).length := by
      enc_len [Circuit.encGate, Line.code_fst]
    omega

namespace Boolean

/-- **A list of wires encodes in length linear in its count.** If every wire reference of `w` has
encoded length at most `L`, the encoded list `List.ofFn fun i => (w i).toNat` (the arguments of a
line or the outputs of a circuit, over any basis) has length at most `k * (2 * L + 1)`. -/
theorem length_encList_encNat_wires_le {n g k L : ℕ} (w : Fin k → Wire n g)
    (hwire : ∀ i, (encNat (w i).toNat).length ≤ L) :
    (encList encNat (List.ofFn fun i => (w i).toNat)).length ≤ k * (2 * L + 1) := by
  have h := length_encList_le encNat (List.ofFn fun i => (w i).toNat) (b := L) fun i hi => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    exact hwire j
  rwa [List.length_ofFn] at h

/-- Every De Morgan gate list has encoded length at most `c.size * (23 + 8 * L)` whenever every
encoded wire reference in `c` has length at most `L`. -/
theorem length_encList_encGate_le {n m : ℕ} (c : Circuit signature n m) {L : ℕ}
    (hwire : ∀ w : Wire n c.size, (encNat w.toNat).length ≤ L) :
    (encList encGate c.code.1).length ≤ c.size * (23 + 8 * L) := by
  have hgate (line : Line signature n c.size) : (encGate line.code).length ≤ 11 + 4 * L := by
    have hop : (encOp line.op).length ≤ 4 := by
      cases line.op with
      | const b => cases b <;> decide
      | _ => decide
    have hargs : (encList encNat line.code.2).length ≤ 2 * (2 * L + 1) := by
      have h := length_encList_encNat_wires_le line.wires fun j => hwire (line.wires j)
      have ha : line.code.2.length ≤ 2 := by grind [Line.length_code_snd]
      exact h.trans (Nat.mul_le_mul_right _ (by simpa [Line.length_code_snd] using ha))
    enc_len [encGate, Line.code_fst]
  have h := length_encList_le encGate c.code.1 (b := 11 + 4 * L) fun g hg => by
    rw [Circuit.code, Program.code_eq_ofFn_lines] at hg
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
    exact hgate (c.program.lines j)
  rw [show c.code.1.length = c.size from Program.length_code c.program] at h
  nlinarith

/-- The full code of a typed De Morgan circuit has polynomially bounded encoded length. -/
theorem length_encCode_le {n m : ℕ} (c : Circuit signature n m) :
    (encCode c.code).length ≤
      2 * c.size * (23 + 8 * (n + c.size)) + 1 + m * (2 * (n + c.size) + 1) := by
  have hgates := length_encList_encGate_le c (L := n + c.size) fun w =>
    (length_encNat_le_self _).trans (Wire.toNat_lt w).le
  have houtputs : (encList encNat c.code.2).length ≤ m * (2 * (n + c.size) + 1) := by
    simpa [Circuit.code] using length_encList_encNat_wires_le (L := n + c.size) c.outputs
      fun j => (length_encNat_le_self _).trans (Wire.toNat_lt (c.outputs j)).le
  simp only [encCode, length_encProd]
  nlinarith

/-- Circuits with polynomially bounded input width and gate count have polynomially
bounded encoded length, including the unary width and output-wire list. -/
theorem exists_polynomiallyBounded_length_encCircuit (m : ℕ) {q g : ℕ → ℕ}
    (hq : PolynomiallyBounded q) (hg : PolynomiallyBounded g) :
    ∃ E : ℕ → ℕ, PolynomiallyBounded E ∧ ∀ n (c : Σ i, Circuit signature i m),
      c.1 ≤ q n → c.2.size ≤ g n → (encCircuit m c).length ≤ E n := by
  refine ⟨fun n => 2 * q n + 1 +
    (2 * g n * (23 + 8 * (q n + g n)) + 1 + m * (2 * (q n + g n) + 1)), by fun_prop, ?_⟩
  intro n c hq' hg'
  rw [encCircuit_apply, length_encProd]
  simp only [encUnary_apply, List.length_replicate]
  exact (Nat.add_le_add_left (length_encCode_le c.2) _).trans (by gcongr)

end Boolean

/-- **Serialized code length under bounded arity and operation encoding**: if every gate of `c`
has arity at most `K`, every operation encodes in at most `P` bits, and every wire reference encodes
in at most `L` bits, then `Circuit.encCode encOp c.code` has length at most
`2 * (c.size * (2 * (2 * P + 1 + K * (2 * L + 1)) + 1)) + 1 + m * (2 * L + 1)`. -/
theorem Circuit.length_encCode_le_of_arity_le {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (encOp : σ.Op ↪ List Bool) {K P L : ℕ}
    (harity : ∀ k : Fin c.size, σ.Arity (c.program.lines k).op ≤ K)
    (hop : ∀ g ∈ c.code.1, (encOp g.1).length ≤ P)
    (hwire : ∀ w : Wire n c.size, (encNat w.toNat).length ≤ L) :
    (Circuit.encCode encOp c.code).length ≤
      2 * (c.size * (2 * (2 * P + 1 + K * (2 * L + 1)) + 1)) + 1 + m * (2 * L + 1) := by
  have hline (gate : σ.Op × List ℕ) (hgate : gate ∈ c.code.1) :
      (Circuit.encGate encOp gate).length ≤ 2 * P + 1 + K * (2 * L + 1) := by
    have hr := hop gate hgate
    change gate ∈ c.program.code at hgate
    rw [Program.code_eq_ofFn_lines] at hgate
    obtain ⟨line, rfl⟩ := List.mem_ofFn.mp hgate
    set ln := c.program.lines line
    have hlen : (encList encNat ln.code.2).length ≤ K * (2 * L + 1) :=
      (Boolean.length_encList_encNat_wires_le (L := L) ln.wires
        fun j => hwire (ln.wires j)).trans (Nat.mul_le_mul_right _ (harity line))
    enc_len [Circuit.encGate]
  have hg := (length_encList_le (Circuit.encGate encOp) c.code.1
    (b := 2 * P + 1 + K * (2 * L + 1)) hline).trans_eq
    (congrArg (· * _) (Circuit.length_code_fst c))
  have ho : (encList encNat c.code.2).length ≤ m * (2 * L + 1) :=
    Boolean.length_encList_encNat_wires_le c.outputs fun j => hwire (c.outputs j)
  enc_len [Circuit.encCode]

/-- **Circuit encoding length under bounded arity and operation encoding**: wraps
`Circuit.length_encCode_le_of_arity_le` at the automatic wire bit-length bound `n + c.size`. -/
theorem Circuit.length_encCircuit_le_of_arity_le {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (encOp : σ.Op ↪ List Bool) {K P : ℕ}
    (harity : ∀ k : Fin c.size, σ.Arity (c.program.lines k).op ≤ K)
    (hop : ∀ g ∈ c.code.1, (encOp g.1).length ≤ P) :
    (Circuit.encCircuit encOp m ⟨n, c⟩).length ≤
      2 * n + 1 + (2 * (c.size * (2 * (2 * P + 1 + K * (2 * (n + c.size) + 1)) + 1)) + 1 +
        m * (2 * (n + c.size) + 1)) := by
  have hcode := Circuit.length_encCode_le_of_arity_le c encOp harity hop
    fun w => (length_encNat_le_self _).trans (Wire.toNat_lt w).le
  rw [Circuit.encCircuit_apply, length_encProd, encUnary_apply, List.length_replicate]
  exact Nat.add_le_add_left hcode _

end Cslib.Circuits
