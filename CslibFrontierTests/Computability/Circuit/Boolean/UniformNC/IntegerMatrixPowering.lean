/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.UniformNC.IntegerMatrixPowering
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib

set_option linter.privateModule false

/-!
# Client and boundary tests for `UniformNC.IntegerMatrixPowering`

Concrete evaluation, multi-bit carry propagation, non-power-of-2 horizon (`T = 3, 5`),
input-dependence, depth, gate-count, and `ComputableInLogSpace` uniformity witnesses exercising
`Cslib.Circuits.Boolean.IntMatPow.matPowCircuit`, `code_matPowCircuit`, `size_matPowCircuit`,
`totalGates_le`, `depth_matPowCircuit_le`, `eval_matPowCircuit_eq_true_iff`,
`totalGates_inSpace`, `outWire_inSpace`, and `gateCode_inSpace`.
-/

namespace CslibFrontierTests.IntegerMatrixPowering

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.IntMatPow
open Cslib.Circuits.Boolean.MatrixSquaring Cslib.Complexity.CircuitValue
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-- `1 × 1` absorbing matrix `[[2]]`: bit `0` is `false`, bit `1` is `true`. -/
private def absorbingOneGate (_ _ b : ℕ) : Op × List ℕ :=
  if b = 1 then (Op.const true, []) else (Op.const false, [])

private theorem absorbingOneGate_wf : BaseBitGateWf 0 1 absorbingOneGate := by
  intro _ _ _ _ _ _
  dsimp only [absorbingOneGate]
  split_ifs <;> exact ⟨rfl, fun _ h => by cases h⟩

/-- `2 × 2` scaled Markov matrix `A = [[1, 1], [0, 2]]` (row sums equal `2`):
`A ^ t = [[1, 2 ^ t - 1], [0, 2 ^ t]]`, exercising multi-bit carries across all `T + 1` bits. -/
private def markov2Gate (u v b : ℕ) : Op × List ℕ :=
  if b = 0 then
    if u = 0 ∧ (v = 0 ∨ v = 1) then (Op.const true, []) else (Op.const false, [])
  else
    if u = 1 ∧ v = 1 then (Op.const true, []) else (Op.const false, [])

private theorem markov2Gate_wf (n : ℕ) : BaseBitGateWf n 2 markov2Gate := by
  intro _ _ _ _ _ _
  dsimp only [markov2Gate]
  split_ifs <;> exact ⟨rfl, fun _ h => by cases h⟩

private theorem markov2Gate_row : ∀ u : Fin 2, ∑ v : Fin 2,
    ((baseGateEval (n := 0) Fin.elim0 (markov2Gate u.val v.val 0)).toNat +
      2 * (baseGateEval (n := 0) Fin.elim0 (markov2Gate u.val v.val 1)).toNat) ≤ 2 := by
  intro u
  fin_cases u <;> decide

/-- Input-dependent `2 × 2` matrix on `n = 1` bit: from state `0`, transition with count `2` to
state `1` if `x 0 = true` and stay at `0` with count `2` if `x 0 = false`; state `1` is absorbing
with count `2`. -/
private def inputSwitchGate (u v b : ℕ) : Op × List ℕ :=
  if b = 1 then
    if u = 0 ∧ v = 1 then (Op.or, [0, 0])
    else if u = 0 ∧ v = 0 then (Op.not, [0])
    else if u = 1 ∧ v = 1 then (Op.const true, [])
    else (Op.const false, [])
  else (Op.const false, [])

private theorem inputSwitchGate_wf : BaseBitGateWf 1 2 inputSwitchGate := by
  intro _ _ _ _ _ _
  dsimp only [inputSwitchGate]
  split_ifs
  · exact ⟨rfl, fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> decide⟩
  · exact ⟨rfl, fun w hw => by
      simp only [List.mem_singleton] at hw
      subst hw
      decide⟩
  · exact ⟨rfl, fun _ h => by cases h⟩
  · exact ⟨rfl, fun _ h => by cases h⟩
  · exact ⟨rfl, fun _ h => by cases h⟩

/-- `V = 1, T = 1` boundary: `[[2]] ^ 1 = [[2]]` passes the threshold `2 ^ 0 = 1` when state `0`
accepts, fails when state `0` does not accept, and obeys `depth_matPowCircuit_le`,
`size_matPowCircuit`, and `totalGates_le`. -/
example :
    (matPowCircuit 0 1 1 absorbingOneGate (fun _ => true) 0
        (by decide) absorbingOneGate_wf).eval interpretation Fin.elim0 0 = true ∧
    (matPowCircuit 0 1 1 absorbingOneGate (fun _ => false) 0
        (by decide) absorbingOneGate_wf).eval interpretation Fin.elim0 0 = false ∧
    (matPowCircuit 0 1 1 absorbingOneGate (fun _ => true) 0
        (by decide) absorbingOneGate_wf).depth ≤ 74 ∧
    (matPowCircuit 0 1 1 absorbingOneGate (fun _ => true) 0
        (by decide) absorbingOneGate_wf).size ≤ 1600 := by
  have hrow : ∀ u : Fin 1, ∑ v : Fin 1,
      ((baseGateEval (n := 0) Fin.elim0 (absorbingOneGate u.val v.val 0)).toNat +
        2 * (baseGateEval (n := 0) Fin.elim0 (absorbingOneGate u.val v.val 1)).toNat) ≤ 2 := by
    intro u
    fin_cases u
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eval_matPowCircuit_eq_true_iff _ _ _ _ _ _ (by decide) _ _ _ hrow]
    decide
  · rw [Bool.eq_false_iff, ne_eq,
      eval_matPowCircuit_eq_true_iff _ _ _ _ _ _ (by decide) _ _ _ hrow]
    decide
  · exact (depth_matPowCircuit_le 0 1 1 absorbingOneGate (fun _ => true) 0
      (by decide) absorbingOneGate_wf).trans (by decide)
  · rw [size_matPowCircuit]
    exact (totalGates_le (V := 1) (T := 1) (by decide)).trans (by decide)

/-- Non-power-of-2 horizon `T = 3 = 11₂` (`A ^ 3 = [[1, 7], [0, 8]]`, threshold `2 ^ 2 = 4`):
accepting state `1` has sum `7 ≥ 4` (`true`), while accepting state `0` has sum `1 < 4`
(`false`). -/
example :
    (matPowCircuit 0 2 3 markov2Gate (fun v => decide (v = 1)) 0
        (by decide) (markov2Gate_wf 0)).eval interpretation Fin.elim0 0 = true ∧
    (matPowCircuit 0 2 3 markov2Gate (fun v => decide (v = 0)) 0
        (by decide) (markov2Gate_wf 0)).eval interpretation Fin.elim0 0 = false := by
  refine ⟨?_, ?_⟩
  · rw [eval_matPowCircuit_eq_true_iff _ _ _ _ _ _ (by decide) _ _ _ markov2Gate_row]
    decide
  · rw [Bool.eq_false_iff, ne_eq,
      eval_matPowCircuit_eq_true_iff _ _ _ _ _ _ (by decide) _ _ _ markov2Gate_row]
    decide

/-- Non-power-of-2 horizon `T = 5 = 101₂` exercising a zero binary-exponentiation bit (`bit 1 = 0`,
multiplying by `I_V`) and 5-bit carry propagation (`A ^ 5 = [[1, 31], [0, 32]]`, threshold
`2 ^ 4 = 16`). -/
example :
    (matPowCircuit 0 2 5 markov2Gate (fun v => decide (v = 1)) 0
        (by decide) (markov2Gate_wf 0)).eval interpretation Fin.elim0 0 = true ∧
    (matPowCircuit 0 2 5 markov2Gate (fun v => decide (v = 0)) 0
        (by decide) (markov2Gate_wf 0)).eval interpretation Fin.elim0 0 = false := by
  refine ⟨?_, ?_⟩
  · rw [eval_matPowCircuit_eq_true_iff _ _ _ _ _ _ (by decide) _ _ _ markov2Gate_row]
    decide
  · rw [Bool.eq_false_iff, ne_eq,
      eval_matPowCircuit_eq_true_iff _ _ _ _ _ _ (by decide) _ _ _ markov2Gate_row]
    decide

/-- Input-dependent transitions distinguish `![true]` (`(A ^ 2)[0, 1] = 4 ≥ 2`) from `![false]`
(`(A ^ 2)[0, 1] = 0 < 2`), with exact gate count `totalGates 2 2`. -/
example :
    (matPowCircuit 1 2 2 inputSwitchGate (fun v => decide (v = 1)) 0
        (by decide) inputSwitchGate_wf).eval interpretation ![true] 0 = true ∧
    (matPowCircuit 1 2 2 inputSwitchGate (fun v => decide (v = 1)) 0
        (by decide) inputSwitchGate_wf).eval interpretation ![false] 0 = false ∧
    (matPowCircuit 1 2 2 inputSwitchGate (fun v => decide (v = 1)) 0
        (by decide) inputSwitchGate_wf).size = totalGates 2 2 := by
  have hrow_t : ∀ u : Fin 2, ∑ v : Fin 2,
      ((baseGateEval (n := 1) ![true] (inputSwitchGate u.val v.val 0)).toNat +
        2 * (baseGateEval (n := 1) ![true] (inputSwitchGate u.val v.val 1)).toNat) ≤ 2 := by
    intro u
    fin_cases u <;> decide
  have hrow_f : ∀ u : Fin 2, ∑ v : Fin 2,
      ((baseGateEval (n := 1) ![false] (inputSwitchGate u.val v.val 0)).toNat +
        2 * (baseGateEval (n := 1) ![false] (inputSwitchGate u.val v.val 1)).toNat) ≤ 2 := by
    intro u
    fin_cases u <;> decide
  refine ⟨?_, ?_, size_matPowCircuit 1 2 2 inputSwitchGate (fun v => decide (v = 1)) 0
      (by decide) inputSwitchGate_wf⟩
  · rw [eval_matPowCircuit_eq_true_iff _ _ _ _ _ _ (by decide) _ _ _ hrow_t]
    decide
  · rw [Bool.eq_false_iff, ne_eq,
      eval_matPowCircuit_eq_true_iff _ _ _ _ _ _ (by decide) _ _ _ hrow_f]
    decide

/-- Uniform `n`-input `2 × 2` family with growing horizon `T = n + 1`. -/
private def uniformMarkovFamily (n : ℕ) : Circuit signature n 1 :=
  matPowCircuit n 2 (n + 1) markov2Gate (fun v => decide (v = 1)) 0 (by decide) (markov2Gate_wf n)

private theorem markov2Gate_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {i : α → ℕ} (hi : ComputableInSpaceWithOutput i encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun x => markov2Gate ((i x - 2) / 2 / 2) ((i x - 2) / 2 % 2) ((i x - 2) % 2))
      encIn encGate Bs := by
  have hrem := budget_natSub hi (budget_const 2)
  have hpair := budget_natDiv hrem (budget_const 2)
  have hu := budget_natDiv hpair (budget_const 2)
  have hv := budget_natMod hpair (budget_const 2)
  have hb := budget_natMod hrem (budget_const 2)
  have c0 := budget_boolAnd (budget_natEq hu (budget_const 0))
    (budget_boolOr (budget_natEq hv (budget_const 0)) (budget_natEq hv (budget_const 1)))
  have c1 := budget_boolAnd (budget_natEq hu (budget_const 1)) (budget_natEq hv (budget_const 1))
  have gT :
    ComputableInSpaceWithOutput (fun _ : α => (Op.const true, ([] : List ℕ))) encIn encGate Bs :=
    budget_const (encB := encGate) (Op.const true, [])
  have gF :
    ComputableInSpaceWithOutput (fun _ : α => (Op.const false, ([] : List ℕ))) encIn encGate Bs :=
    budget_const (encB := encGate) (Op.const false, [])
  simpa only [markov2Gate, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using
    budget_ite (budget_natEq hb (budget_const 0)) (budget_ite c0 gT gF) (budget_ite c1 gT gF)

/-- End-to-end logspace uniformity witness combining `code_matPowCircuit`, `totalGates_le`,
`totalGates_inSpace`, `outWire_inSpace`, `gateCode_inSpace`, and
`MatrixSquaring.computableInLogSpace_encCircuit` for a growing horizon `T = n + 1`. -/
example :
    ComputableInLogSpace
      (fun n => (⟨n, uniformMarkovFamily n⟩ : Σ n, Circuit signature n 1))
      encUnary (encCircuit 1) := by
  have hin : (fun p : (ℕ × ℕ × ℕ) × Bool => (WriterSpec.encStepIn p).length) ≼
      fun p => wBudget p.1 :=
    .of_le_linear 2 2 fun p => by
      simp only [WriterSpec.encStepIn, length_encProd, encBool_apply, List.length_cons,
        List.length_nil, wBudget]
      omega
  have hp1 : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => p.1)
      WriterSpec.encStepIn encNat3 fun p => wBudget p.1 :=
    (ComputableInSpaceWithOutput.fst encNat3 encBool).weaken hin
  have hp12 : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => p.1.2)
      WriterSpec.encStepIn (encProd encNat encNat) fun p => wBudget p.1 :=
    budget_comp_linear (ComputableInSpaceWithOutput.snd encNat (encProd encNat encNat)) hp1
  have hn : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1 :=
    budget_comp_linear (ComputableInSpaceWithOutput.fst encNat encNat) hp12
  have hi : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => p.1.2.2)
      WriterSpec.encStepIn encNat fun p => wBudget p.1 :=
    budget_comp_linear (ComputableInSpaceWithOutput.snd encNat encNat) hp12
  have hV : ComputableInSpaceWithOutput (fun _ : (ℕ × ℕ × ℕ) × Bool => (2 : ℕ))
      WriterSpec.encStepIn encNat fun p => wBudget p.1 := budget_const 2
  have hT := budget_natAdd hn (budget_const 1)
  have hstart : ComputableInSpaceWithOutput (fun _ : (ℕ × ℕ × ℕ) × Bool => (0 : ℕ))
      WriterSpec.encStepIn encNat fun p => wBudget p.1 := budget_const 0
  have hpoly : PolynomiallyBounded fun n => totalGates 2 (n + 1) :=
    PolynomiallyBounded.of_forall_le (1600 * 8) 3 fun n => by
      have hle := totalGates_le (V := 2) (T := n + 1) (by decide)
      have hpow : (n + 2) ^ 3 ≤ 8 * (n + 1) ^ 3 := by
        have : n + 2 ≤ 2 * (n + 1) := by omega
        calc (n + 2) ^ 3 ≤ (2 * (n + 1)) ^ 3 := Nat.pow_le_pow_left this 3
          _ = 8 * (n + 1) ^ 3 := by ring
      calc totalGates 2 (n + 1) ≤ 200 * 2 ^ 3 * (n + 1 + 1) ^ 3 := hle
        _ = 1600 * (n + 2) ^ 3 := by ring
        _ ≤ 1600 * (8 * (n + 1) ^ 3) := Nat.mul_le_mul_left 1600 hpow
        _ = 1600 * 8 * (n + 1) ^ 3 := by ring
  exact computableInLogSpace_encCircuit uniformMarkovFamily
    (fun n => totalGates 2 (n + 1))
    (fun n i => gateCode n 2 (n + 1) markov2Gate (fun v => decide (v = 1)) 0 i)
    (fun n => outWire n 2 (n + 1))
    (fun n => code_matPowCircuit n 2 (n + 1) markov2Gate (fun v => decide (v = 1)) 0 (by decide) _)
    hpoly
    (totalGates_inSpace hV hT)
    (gateCode_inSpace (baseBitGate := fun _ => markov2Gate)
      (acceptRow := fun _ v => decide (v = 1))
      hn hV hT hstart hi (markov2Gate_inSpace hi) (fun hj => budget_natEq hj (budget_const 1)))
    (outWire_inSpace hn hV hT)

end CslibFrontierTests.IntegerMatrixPowering
