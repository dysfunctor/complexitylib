/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.UniformNC.EvalSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

set_option linter.privateModule false

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.UniformNC.EvalSpace`

Concrete witnesses exercising `evalCircuitOnBits` across all De Morgan gate kinds (`.const`,
`.not`, `.and`, `.or`), multi-level depth, zero-input circuits, and length-mismatch inputs,
together with a client instantiation of `computableInSpace_evalCircuit_depth`.
-/

namespace CslibFrontierTests.UniformNC.EvalSpace

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM
    Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-- A 1-gate `AND` circuit on 2 inputs. -/
private def andCircuit : Circuit signature 2 1 where
  size := 1
  program := Program.empty.gate ⟨.and, ![.input 0, .input 1]⟩
  outputs := fun _ => .gate 0

example : evalCircuitOnBits ([true, true], ⟨2, andCircuit⟩) = true := rfl
example : evalCircuitOnBits ([true, false], ⟨2, andCircuit⟩) = false := rfl
example : evalCircuitOnBits ([true], ⟨2, andCircuit⟩) = false := rfl
example : evalCircuitOnBits ([true, true, true], ⟨2, andCircuit⟩) = false := rfl

/-- A 0-input circuit computing the constant `true`. -/
private def constTrueCircuit : Circuit signature 0 1 where
  size := 1
  program := Program.empty.gate ⟨.const true, Fin.elim0⟩
  outputs := fun _ => .gate 0

example : evalCircuitOnBits ([], ⟨0, constTrueCircuit⟩) = true := rfl
example : evalCircuitOnBits ([false], ⟨0, constTrueCircuit⟩) = false := rfl

/-- A depth-3 De Morgan circuit on 3 inputs computing `¬(x₀ ∧ x₁) ∨ (x₂ ∧ true)`. -/
private def mixedCircuit : Circuit signature 3 1 where
  size := 5
  program :=
    (((((Program.empty (σ := signature) (inputCount := 3)).gate
      ⟨Op.and, ![Wire.input 0, Wire.input 1]⟩).gate
      ⟨Op.not, ![Wire.gate 0]⟩).gate
      ⟨Op.const true, Fin.elim0⟩).gate
      ⟨Op.and, ![Wire.input 2, Wire.gate 2]⟩).gate
      ⟨Op.or, ![Wire.gate 1, Wire.gate 3]⟩
  outputs := fun _ => .gate 4

example : evalCircuitOnBits ([true, true, false], ⟨3, mixedCircuit⟩) = false := rfl
example : evalCircuitOnBits ([true, true, true], ⟨3, mixedCircuit⟩) = true := rfl
example : evalCircuitOnBits ([true, false, false], ⟨3, mixedCircuit⟩) = true := rfl
example : mixedCircuit.depth = 3 := by decide

/-- Fixing `mixedCircuit` yields a logspace-bounded evaluation map on input bit words via
`computableInSpace_evalCircuit_depth`. -/
example :
    ComputableInSpaceWithOutput (fun x : List Bool => evalCircuitOnBits (x, ⟨3, mixedCircuit⟩))
      encBits encBool fun x => Nat.log2 x.length := by
  have hpair : ComputableInLogSpace
      (fun x : List Bool => (x, (⟨3, mixedCircuit⟩ : Σ n, Circuit signature n 1)))
      encBits (encProd encBits (encCircuit 1)) :=
    ComputableInLogSpace.pair ComputableInLogSpace.id (ComputableInLogSpace.const _)
  refine (computableInSpace_evalCircuit_depth.comp_logSpace hpair).weaken
    ⟨mixedCircuit.depth + (encCircuit 1 ⟨3, mixedCircuit⟩).length + 6, fun x => ?_⟩
  set c := (encCircuit 1 ⟨3, mixedCircuit⟩).length
  have hlog : Nat.log2 (encProd encBits (encCircuit 1) (x, ⟨3, mixedCircuit⟩)).length ≤
      Nat.log2 x.length + c + 3 := by
    have hlen : (encProd encBits (encCircuit 1) (x, ⟨3, mixedCircuit⟩)).length =
        2 * x.length + 1 + c := by simp [c]
    rw [hlen]
    refine Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr ?_)
    have hx : x.length < 2 ^ (Nat.log2 x.length + 1) := Nat.lt_log2_self
    have hc : c + 1 ≤ 2 ^ (c + 1) := Nat.lt_two_pow_self.le
    have h1 : 2 * x.length < 2 ^ (Nat.log2 x.length + c + 2) :=
      calc 2 * x.length < 2 * 2 ^ (Nat.log2 x.length + 1) := by omega
        _ = 2 ^ (Nat.log2 x.length + 2) := by ring
        _ ≤ 2 ^ (Nat.log2 x.length + c + 2) := Nat.pow_le_pow_right two_pos (by omega)
    have h2 : c + 1 ≤ 2 ^ (Nat.log2 x.length + c + 2) :=
      hc.trans (Nat.pow_le_pow_right two_pos (by omega))
    have hpow : 2 ^ (Nat.log2 x.length + c + 3) =
        2 ^ (Nat.log2 x.length + c + 2) + 2 ^ (Nat.log2 x.length + c + 2) := by
      rw [Nat.pow_succ, Nat.mul_two]
    omega
  have hmul : (mixedCircuit.depth + c + 6) * (Nat.log2 x.length + 1) ≥
      mixedCircuit.depth + c + 6 + 6 * Nat.log2 x.length := by
    have h1 : 1 ≤ Nat.log2 x.length + 1 := Nat.succ_pos _
    nlinarith
  simp only [encBits_apply]
  omega

end CslibFrontierTests.UniformNC.EvalSpace
