/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Threshold.IteratedArithmetic

/-!
# Tests for fixed-depth `TC⁰` iterated arithmetic

Concrete instance checks exercising `iteratedAddVal`, `iteratedAddCircuit`, `iteratedMulVal`,
`exists_iteratedMul_circuit`, `modConstCircuit`, `modSubsetProdVal`,
`exists_modSubsetProd_circuit`, and `iteratedMulLanguage` (including an out-of-range bit-index
boundary witness).
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.Threshold.IteratedArithmetic

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Threshold

/-- Pack `2, 3, 1` as three 2-bit little-endian words (`2 + 3 + 1 = 6 = 0b0110`). -/
example :
    let x : BitString (3 * 2) := ![false, true, true, true, true, false]
    iteratedAddVal 3 2 x = 6 ∧
    (iteratedAddCircuit 3 2 4).eval interpretation x ⟨1, by decide⟩ = true ∧
    (iteratedAddCircuit 3 2 4).eval interpretation x ⟨0, by decide⟩ = false ∧
    (iteratedAddCircuit 3 2 4).depth ≤ 14 := by
  intro x
  refine ⟨by decide, ?_, ?_, depth_iteratedAddCircuit_le 3 2 4⟩
  · rw [eval_iteratedAddCircuit]; decide
  · rw [eval_iteratedAddCircuit]; decide

/-- Pack `2, 3, 3` as three 2-bit little-endian words (`2 * 3 * 3 = 18 = 0b10010`). -/
example :
    let x : BitString (3 * 2) := ![false, true, true, true, true, true]
    iteratedMulVal 3 2 x = 18 ∧
    ∃ C : Circuit Threshold.signature (3 * 2) 5,
      (∀ y j, C.eval interpretation y j = (iteratedMulVal 3 2 y).testBit j.val) ∧
      C.eval interpretation x ⟨4, by decide⟩ = true ∧
      C.eval interpretation x ⟨0, by decide⟩ = false ∧
      C.depth ≤ 48 := by
  intro x
  refine ⟨by decide, ?_⟩
  obtain ⟨C, heval, hdepth, -, -⟩ := exists_iteratedMul_circuit 3 2 5
  refine ⟨C, heval, ?_, ?_, hdepth⟩
  · rw [heval]; decide
  · rw [heval]; decide

/-- `13 % 5 = 3 = 0b011` via `modConstCircuit 4 5` (`Nat.size 5 = 3`). -/
example :
    let x : BitString 4 := ![true, false, true, true]
    (modConstCircuit 4 5).eval interpretation x ⟨1, by decide⟩ = true ∧
    (modConstCircuit 4 5).eval interpretation x ⟨2, by decide⟩ = false ∧
    (modConstCircuit 4 5).depth ≤ 48 := by
  intro x
  refine ⟨?_, ?_, depth_modConstCircuit_le 4 5⟩
  · rw [eval_modConstCircuit]; decide
  · rw [eval_modConstCircuit]; decide

/-- `(2 * 3 * 1 * 4) % 7 = 24 % 7 = 3` via `modSubsetProdVal` and `exists_modSubsetProd_circuit`. -/
example :
    let α : Fin 3 → ℕ := ![3, 5, 4]
    let x : BitString 3 := ![true, false, true]
    modSubsetProdVal 7 2 α x = 3 ∧
    ∃ C : Circuit Threshold.signature 3 (Nat.size 7),
      (∀ y j, C.eval interpretation y j = (modSubsetProdVal 7 2 α y).testBit j.val) ∧
      C.eval interpretation x ⟨0, by decide⟩ = true ∧
      C.eval interpretation x ⟨2, by decide⟩ = false ∧
      C.depth ≤ 97 := by
  intro α x
  refine ⟨by decide, ?_⟩
  obtain ⟨C, heval, hdepth, -, -⟩ := exists_modSubsetProd_circuit (n := 3) (M := 7) 2 α
  refine ⟨C, heval, ?_, ?_, hdepth⟩
  · rw [heval]; decide
  · rw [heval]; decide

/-- Boundary check at `M = 0`: `Nat.size 0 = 0`, so `exists_modConst_circuit` and
`exists_modSubsetProd_circuit` instantiate unconditionally without `1 ≤ M` and satisfy their
depth/size/wire bounds (with output correctness vacuous on `Fin (Nat.size 0)`). -/
example :
    (∃ C : Circuit Threshold.signature 4 (Nat.size 0),
      (∀ y k, C.eval interpretation y k = ((BitString.equivFin 4 y : ℕ) % 0).testBit k.val) ∧
      C.depth ≤ 48 ∧ C.size ≤ modConstWireBound 4 (Nat.size 0) ∧
      C.totalFanIn ≤ modConstWireBound 4 (Nat.size 0)) ∧
    (∃ D : Circuit Threshold.signature 3 (Nat.size 0),
      (∀ y k,
        D.eval interpretation y k = (modSubsetProdVal 0 2 (fun _ => 3) y).testBit k.val) ∧
      D.depth ≤ 97 ∧ D.size ≤ modSubsetProdWireBound 3 (Nat.size 0) ∧
      D.totalFanIn ≤ modSubsetProdWireBound 3 (Nat.size 0)) :=
  ⟨exists_modConst_circuit (B := 4) (M := 0),
   exists_modSubsetProd_circuit (n := 3) (M := 0) 2 (fun _ => 3)⟩

/-- `eval_modConstCircuit` and `eval_modSubsetProdCircuit` also instantiate at `M = 0` without
a `1 ≤ M` premise. -/
example (x : BitString 4) (j : Fin (Nat.size 0)) :
    (modConstCircuit 4 0).eval interpretation x j =
      ((BitString.equivFin 4 x : ℕ) % 0).testBit j.val ∧
    (modSubsetProdCircuit 3 0 2 (fun _ => 3)).eval interpretation ![true, false, true] j =
      (modSubsetProdVal 0 2 (fun _ => 3) ![true, false, true]).testBit j.val :=
  ⟨eval_modConstCircuit x j, eval_modSubsetProdCircuit 2 _ _ j⟩

/-- `iteratedMulLanguage` on `N = 8` (`k = 2`, operands `3` and `3`, product `9 = 0b1001`):
bit `3` accepts, bit `1` rejects, and out-of-range index `4 = k²` rejects. -/
example :
    iteratedMulLanguage.slice 8 ![true, true, true, true, true, true, false, false] = true ∧
    iteratedMulLanguage.slice 8 ![true, true, true, true, true, false, false, false] = false ∧
    iteratedMulLanguage.slice 8 ![true, true, true, true, false, false, true, false] = false ∧
    iteratedMulLanguage ∈ TC0Wires ∧
    iteratedMulLanguage ∈ TC0 := by
  have hslice (x : BitString 8) :
      iteratedMulLanguage.slice 8 x =
        let idxVal := (BitString.equivFin 3 fun r => x ⟨4 + r.val, by omega⟩ : ℕ)
        decide (idxVal < 4) &&
          (iteratedMulVal 2 2 fun p => x ⟨p.val, by omega⟩).testBit idxVal := by
    have haux (k idxW : ℕ) (hk : k = 2) (hsz : idxW = 3)
        (h1 : ∀ p : Fin (k * k), p.val < 8) (h2 : ∀ r : Fin idxW, k * k + r.val < 8) :
        (let idxVal := (BitString.equivFin idxW fun r => x ⟨k * k + r.val, h2 r⟩ : ℕ)
         decide (idxVal < k * k) &&
           (iteratedMulVal k k fun p => x ⟨p.val, h1 p⟩).testBit idxVal) =
        (let idxVal := (BitString.equivFin 3 fun r => x ⟨4 + r.val, by omega⟩ : ℕ)
         decide (idxVal < 4) &&
           (iteratedMulVal 2 2 fun p => x ⟨p.val, by omega⟩).testBit idxVal) := by
      subst hk; subst hsz; rfl
    rw [iteratedMulLanguage, Language.slice_ofSlices]
    exact haux _ _ (Nat.sqrt_eq 2) (by rw [Nat.sqrt_eq 2]; decide) _ _
  refine ⟨?_, ?_, ?_, iteratedMulLanguage_mem_TC0Wires, iteratedMulLanguage_mem_TC0⟩
  · rw [hslice]; decide
  · rw [hslice]; decide
  · rw [hslice]; decide

end CslibFrontierTests.Computability.Circuit.Boolean.Threshold.IteratedArithmetic
