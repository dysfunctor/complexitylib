/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.UniformNC.MatrixSquaring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib

set_option linter.privateModule false

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.UniformNC.MatrixSquaring`

Concrete witnesses exercising `reachCircuit`, `size_reachCircuit`, `depth_reachCircuit_le`,
`eval_reachCircuit_eq_true_iff` (positive reachability, reflexive self-loop, missing intermediate
edge, and asymmetric reverse non-reachability), and `computableInLogSpace_encCircuit`.
-/

namespace CslibFrontierTests.MatrixSquaring

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.MatrixSquaring
open Cslib.Complexity.CircuitValue Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-- Directed 3-vertex path `0 → 1 → 2` whose two edges are gated by input bits `0` and `1`. -/
private def pathBaseGate (u v : ℕ) : Op × List ℕ :=
  if u = 0 ∧ v = 1 then (Op.or, [0, 0])
  else if u = 1 ∧ v = 2 then (Op.or, [1, 1])
  else (Op.const false, [])

private theorem pathBaseGate_wf : BaseGateWf 2 3 pathBaseGate := by
  intro u _ v _
  unfold pathBaseGate
  split_ifs
  · refine ⟨rfl, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  · refine ⟨rfl, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  · exact ⟨rfl, fun _ h => by cases h⟩

private theorem baseGateEval_pathBaseGate (x : BitString 2) (u v : ℕ) :
    baseGateEval x (pathBaseGate u v) =
      if u = 0 ∧ v = 1 then x 0
      else if u = 1 ∧ v = 2 then x 1
      else false := by
  by_cases h1 : u = 0 ∧ v = 1
  · rw [ite_eq_left h1,
      show pathBaseGate u v = (Op.or, [0, 0]) by rw [pathBaseGate, ite_eq_left h1]]
    change (x 0 || x 0) = x 0
    simp only [Bool.or_self]
  · rw [ite_eq_right h1]
    by_cases h2 : u = 1 ∧ v = 2
    · rw [ite_eq_left h2,
        show pathBaseGate u v = (Op.or, [1, 1]) by
          rw [pathBaseGate, ite_eq_right h1, ite_eq_left h2]]
      change (x 1 || x 1) = x 1
      simp only [Bool.or_self]
    · rw [ite_eq_right h2,
        show pathBaseGate u v = (Op.const false, []) by
          rw [pathBaseGate, ite_eq_right h1, ite_eq_right h2]]
      rfl

private def pathCircuit (s t : ℕ) (hs : s < 3) (ht : t < 3) : Circuit signature 2 1 :=
  reachCircuit 2 3 pathBaseGate pathBaseGate_wf s t hs ht

example : (pathCircuit 0 2 (by omega) (by omega)).size = 135 := by
  rw [pathCircuit, size_reachCircuit]
  decide

example : (pathCircuit 0 2 (by omega) (by omega)).depth ≤ 7 := by
  rw [pathCircuit]
  exact (depth_reachCircuit_le 2 3 pathBaseGate pathBaseGate_wf
    0 2 (by omega) (by omega)).trans (by decide)

/-- Positive reachability witness: `0 → 1 → 2` holds when both input bits are `true`. -/
example : (pathCircuit 0 2 (by omega) (by omega)).eval interpretation ![true, true] 0 = true := by
  rw [pathCircuit, eval_reachCircuit_eq_true_iff]
  have h01 : baseGateEval ![true, true] (pathBaseGate 0 1) = true := by
    rw [baseGateEval_pathBaseGate]
    rfl
  have h12 : baseGateEval ![true, true] (pathBaseGate 1 2) = true := by
    rw [baseGateEval_pathBaseGate]
    rfl
  exact Relation.ReflTransGen.trans (.single (b := ⟨1, by omega⟩) h01) (.single h12)

/-- Diagonal self-loop witness: `0` reaches `0` even with no edges enabled. -/
example : (pathCircuit 0 0 (by omega) (by omega)).eval interpretation ![false, false] 0 = true := by
  rw [pathCircuit, eval_reachCircuit_eq_true_iff]

/-- Negative witness (broken path): `0` does not reach `2` when edge `1 → 2` is disabled. -/
example : (pathCircuit 0 2 (by omega) (by omega)).eval interpretation ![true, false] 0 = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [pathCircuit, eval_reachCircuit_eq_true_iff] at h
  have hne : ∀ a b : Fin 3,
      Relation.ReflTransGen
        (fun u v : Fin 3 => baseGateEval ![true, false] (pathBaseGate u.val v.val) = true) a b →
      a.val < 2 → b.val < 2 := by
    intro a b hab
    induction hab with
    | refl => exact id
    | @tail y z _ hyz ih =>
      intro ha
      have hy := ih ha
      rw [baseGateEval_pathBaseGate] at hyz
      by_cases h1 : y.val = 0 ∧ z.val = 1
      · omega
      · rw [ite_eq_right h1] at hyz
        by_cases h2 : y.val = 1 ∧ z.val = 2
        · rw [ite_eq_left h2] at hyz
          exact Bool.noConfusion hyz
        · rw [ite_eq_right h2] at hyz
          exact Bool.noConfusion hyz
  have hlt := hne ⟨0, by omega⟩ ⟨2, by omega⟩ h (by decide)
  dsimp only at hlt
  omega

/-- Negative witness (asymmetric directedness): `2` does not reach `0` even with all edges on. -/
example : (pathCircuit 2 0 (by omega) (by omega)).eval interpretation ![true, true] 0 = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [pathCircuit, eval_reachCircuit_eq_true_iff] at h
  have hmono : ∀ a b : Fin 3,
      Relation.ReflTransGen
        (fun u v : Fin 3 => baseGateEval ![true, true] (pathBaseGate u.val v.val) = true) a b →
      a.val ≤ b.val := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @tail y z _ hyz ih =>
      rw [baseGateEval_pathBaseGate] at hyz
      by_cases h1 : y.val = 0 ∧ z.val = 1
      · omega
      · rw [ite_eq_right h1] at hyz
        by_cases h2 : y.val = 1 ∧ z.val = 2
        · omega
        · rw [ite_eq_right h2] at hyz
          exact Bool.noConfusion hyz
  have hle := hmono ⟨2, by omega⟩ ⟨0, by omega⟩ h
  dsimp only at hle
  omega

/-- Concrete logspace uniformity witness for `computableInLogSpace_encCircuit` on a constant-size
2-vertex reachability circuit family. -/
private def emptyBaseGate (_ _ _ : ℕ) : Op × List ℕ := (Op.const false, [])

private theorem emptyBaseGate_wf (n : ℕ) : BaseGateWf n 2 (emptyBaseGate n) :=
  fun _ _ _ _ => ⟨rfl, fun _ h => by cases h⟩

private def emptyReachFamily (n : ℕ) : Circuit signature n 1 :=
  reachCircuit n 2 (emptyBaseGate n) (emptyBaseGate_wf n) 0 1 (by omega) (by omega)

example : ComputableInLogSpace
    (fun n => (⟨n, emptyReachFamily n⟩ : Σ n, Circuit signature n 1))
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
  have hpoly : PolynomiallyBounded fun _ => numGates 2 := by fun_prop
  exact computableInLogSpace_encCircuit emptyReachFamily
    (fun _ => numGates 2)
    (fun n i => gateCode n 2 (emptyBaseGate n) i)
    (fun n => matWire n 2 (roundCount 2) 0 1)
    (fun n => code_reachCircuit n 2 (emptyBaseGate n) (emptyBaseGate_wf n)
      0 1 (by omega) (by omega))
    hpoly
    (numGates_inSpace hV)
    (gateCode_inSpace hn hV hi (budget_const (encB := encGate) (Op.const false, [])))
    (matWire_inSpace hn hV (roundCount_inSpace hV) (budget_const 0) (budget_const 1))

end CslibFrontierTests.MatrixSquaring
