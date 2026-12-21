/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PackedPublicCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import all CslibFrontier.Computability.WordRAM.Trace.EventOutput
import all CslibFrontier.Computability.WordRAM.Trace.PublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.PublicClock
import all CslibFrontier.Computability.Circuit.Encoding.Basic

/-!
# Circuit size of the actual shared public trace graph

The gate count is the sum of the shared instruction frontend, replicated local
comparison and event emitters, and the shared bitonic memory check. The local
output gate bounds are fixed polynomials of only the local port widths. The
explicit bounds for the shared blocks are supplied by the fetch and trace
compiler results.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean Jobs PublicWiring OutputBuses PublicControl
open PublicClock PublicBuses RowAdjacency EventOutput
open Turing.MultiTapeTM ComputableInPolyTime Polynomial

/-- The canonical trace circuit has one instruction frontend and one memory sorter.
Each public tick adds one comparison bank and one physical event emitter. -/
theorem size_graphCircuit (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ)
    (s : Registers r) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) :
    let k := busWidth r w s.pc t
    (graphCircuit emit addr sel cmp family alu w p t s advice).size =
      (fetchActions addr family alu w k t p).size +
        t * ((comparisonBank sel cmp r w k).size + (emit.circuitry w k).size) +
        (Probe.adviceTraceCheck (w + 1) w t advice).size := by
  simp [graphCircuit, checkMemory, EventOutput.circuitry, bindEvents, emitRow,
    size_join, size_rowAux,
    actionClock, size_shiftRows, size_fromRows]
  ring

private theorem size_le_code {n o : ℕ} (c : Circuit signature n o) :
    c.size ≤ (encCode c.code).length := by
  have h₁ : c.code.1.length ≤ (encList encGate c.code.1).length :=
    SizedListEncoding.length_le (encA := encGate) (encL := encList encGate) _
  rw [Circuit.length_code_fst] at h₁
  change c.size ≤ (encProd (encList encGate) (encList encNat) c.code).length
  rw [length_encProd]
  omega

/-- The two local output circuits have polynomial gate bounds independent of the clock,
instruction tape and advice. -/
theorem exists_rowOutput_size_le (emit : EventOutput.Family) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) :
    ∃ A B : Polynomial ℕ, ∀ r w k : ℕ,
      (comparisonBank sel cmp r w k).size + (emit.circuitry w k).size ≤
        2 + (r + 2) * A.eval (2 * r + 1 + k) + B.eval (2 * w + 1 + k) := by
  obtain ⟨A, hA⟩ := (comparison_uniform sel cmp).exists_polynomial_eval_length_le X
  obtain ⟨B, hB⟩ := emit.uniform.exists_polynomial_eval_length_le X
  refine ⟨A, B, fun r w k => ?_⟩
  have ha : (comparison sel cmp r k).size ≤ A.eval (2 * r + 1 + k) :=
    (size_le_code _).trans (by
      simpa only [eval_X, length_encProd, encUnary_apply, List.length_replicate] using hA (r, k))
  have hb : (emit.circuitry w k).size ≤ B.eval (2 * w + 1 + k) :=
    (size_le_code _).trans (by
      simpa only [eval_X, length_encProd, encUnary_apply, List.length_replicate] using hB (w, k))
  rw [size_comparisonBank]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ ha) 2) hb

/-- The local polynomial per tick is independent of the public description; the two explicitly
charged shared circuits are the compact instruction lookup and the fixed-advice memory sorter. -/
theorem exists_graphCircuit_size_le (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) :
    ∃ A B : Polynomial ℕ, ∀ {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ)
      (s : Registers r) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))),
      let k := busWidth r w s.pc t
      let f := pcBits p.length
      (graphCircuit emit addr sel cmp family alu w p t s advice).size ≤
        t * 125 + 48 * (t + 2 ^ f) * (Nat.clog 2 (t + 2 ^ f) + 1) ^ 2 *
          (f + (5 + (w + (w + w))) + 1) +
        t * (addr.bound.eval (2 * (encNat p.length).length + 1 + k) +
          family.bound.eval (2 * r + 1 + w) + alu.bound.eval (2 * r + 1 + w) +
          (2 + (r + 2) * A.eval (2 * r + 1 + k) + B.eval (2 * w + 1 + k))) +
        (Probe.traceCheck (Nat.clog 2 (advice.length + t)) (w + 1) w).size + 2 := by
  obtain ⟨A, B, hAB⟩ := exists_rowOutput_size_le emit sel cmp
  refine ⟨A, B, fun {r} w p t s advice => ?_⟩
  rw [size_graphCircuit, Probe.size_adviceTraceCheck]
  dsimp only
  let k := busWidth r w s.pc t
  let f := pcBits p.length
  rw [show t * (addr.bound.eval (2 * (encNat p.length).length + 1 + k) +
      family.bound.eval (2 * r + 1 + w) + alu.bound.eval (2 * r + 1 + w) +
      (2 + (r + 2) * A.eval (2 * r + 1 + k) + B.eval (2 * w + 1 + k))) =
      t * (addr.bound.eval (2 * (encNat p.length).length + 1 + k) +
        (family.bound.eval (2 * r + 1 + w) + alu.bound.eval (2 * r + 1 + w))) +
      t * (2 + (r + 2) * A.eval (2 * r + 1 + k) + B.eval (2 * w + 1 + k)) by ring]
  have hp := size_fetchActions addr family alu w k t p
  have hfetch := size_fetch w t p
  have hrow := Nat.mul_le_mul_left t (hAB r w k)
  dsimp only [k] at hp hrow ⊢
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
