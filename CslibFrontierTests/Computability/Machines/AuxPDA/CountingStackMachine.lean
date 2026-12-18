/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.AuxPDA.CountingStackMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-! Concrete checks for `CslibFrontier.Computability.Machines.AuxPDA.CountingStackMachine`. -/

public section

namespace CslibFrontierTests.Computability.Machines.AuxPDA.CountingStackMachine

open Turing Turing.MultiTapeTM

example (e : StepEnv) :
    encStepEnv e =
      encProd (encSilentOption encBool) (encProd encTopStack encBool)
        (e.readBit, e.topStack, e.choice) := rfl

example : safeStackOp .pop none = .stay ∧ applySafeStackOp .pop [] = [] ∧
    applySafeStackOp (.push (some true)) [] = [some true] :=
  ⟨rfl, rfl, rfl⟩

/-- Four-state machine exercising branching, empty-stack pop clamping, stack push, top-of-stack
inspection, and deterministic halting. Accepts iff the first input bit is `true`, with count `1`. -/
@[expose] def sampleMachine : CountingStackMachine (Bool × Bool) where
  init := (false, false)
  query _ := 0
  halted s := s.1
  accept s := s.1 && s.2
  branches s := !s.1 && !s.2
  stackOp s := if !s.1 && s.2 then .push (some true) else .pop
  next
    | ((false, false), ⟨_, _, true⟩) => (false, true)
    | ((false, false), ⟨_, _, false⟩) => (true, false)
    | ((false, true), ⟨some true, some (some true), _⟩) => (true, true)
    | _ => (true, false)

example :
    ({ readBit := some true, topStack := some (some true), choice := false } : StepEnv) ≠
      { readBit := some false, topStack := some (some true), choice := false } ∧
    ({ readBit := some true, topStack := some none, choice := false } : StepEnv) ≠
      { readBit := some true, topStack := none, choice := false } ∧
    sampleMachine.stepState [true] (false, true) [some true] false = (true, true) ∧
    sampleMachine.stepState [true] (false, true) [none] false = (true, false) ∧
    sampleMachine.stepState [] (false, true) [some true] false = (true, false) := by
  decide

private theorem sampleMachine_haltsIn (w : List Bool) :
    sampleMachine.HaltsIn w 2 (false, false) [] := by
  refine .branch rfl rfl (fun b => ?_)
  cases b
  · exact .halt rfl
  · refine .det rfl rfl (.halt ?_)
    cases w with | nil => rfl | cons h _ => cases h <;> rfl

example : sampleMachine.countAccept [true, false] 2 (false, false) [] = 1 ∧
    sampleMachine.countAccept [false, true] 2 (false, false) [] = 0 ∧
    sampleMachine.countAccept [] 2 (false, false) [] = 0 :=
  ⟨rfl, rfl, rfl⟩

example (w : List Bool) :
    sampleMachine.countAccept w 5 (false, false) [] =
      sampleMachine.countAccept w 2 (false, false) [] :=
  CountingStackMachine.HaltsIn.countAccept_eq sampleMachine w (sampleMachine_haltsIn w) (by omega)

example :
    ∃ (k : ℕ) (State : Type) (_ : Finite State)
      (A : CountingAuxPDA k Bool BitStackSym State) (c : ℕ) (tNat : List Bool → ℕ),
      PolyBounded (fun a : List Bool => (encBits a).length) tNat ∧
      A.CountsInTimeAndSpace encBits
        (fun a => sampleMachine.countAccept (encBits a) 2 (false, false) [])
        (fun a => c * (Nat.log2 (encBits a).length + 1)) tNat := by
  let encS : Bool × Bool ↪ List Bool := encProd encBool encBool
  exact sampleMachine.exists_countingAuxPDA_logSpace (enc := encBits) (encS := encS)
    (ComputableInSpaceWithOutput.budget_finite _ (ComputableInSpaceWithOutput.budget_id (.refl _)))
    (ComputableInSpaceWithOutput.budget_finite _ (ComputableInSpaceWithOutput.budget_id (.refl _)))
    (ComputableInSpaceWithOutput.budget_finite _ (ComputableInSpaceWithOutput.budget_id (.refl _)))
    (ComputableInSpaceWithOutput.budget_finite _ (ComputableInSpaceWithOutput.budget_id (.refl _)))
    (ComputableInSpaceWithOutput.budget_finite _ (ComputableInSpaceWithOutput.budget_id (.refl _)))
    (ComputableInSpaceWithOutput.budget_finite _ (ComputableInSpaceWithOutput.budget_id (.refl _)))
    (fun _ => (false, false)) (ComputableInSpaceWithOutput.budget_const (false, false))
    ⟨4, fun _ s _ _ => by
      have hlen : (encS s).length = 4 := by simp [encS]
      omega⟩
    (fun _ => 2) (.const 2) (fun a => sampleMachine_haltsIn (encBits a))

end CslibFrontierTests.Computability.Machines.AuxPDA.CountingStackMachine
