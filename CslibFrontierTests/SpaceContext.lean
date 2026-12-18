/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Tactic.Space

/-!
# `space` tactic, context budgets, and indexed lists

Tests covering:
* stored-register / read-only-input context budgets (`budget_registers`, `budget_subst`,
  `budget_inputLength`, negative `fail_if_success` control);
* indexed list `getD`/`set` with `#guard_msgs` negative control for missing index certificate.
-/

set_option linter.privateModule false

namespace SpaceContextTest

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

abbrev encReg : List Bool × List Bool ↪ List Bool := encProd encBits encBits

abbrev budget (p : (List Bool × List Bool) × List Bool) : ℕ :=
  (encReg p.1).length + Nat.log2 (encBits p.2).length

def step (p : (List Bool × List Bool) × List Bool) : Option (List Bool × List Bool) :=
  if p.1.1.all id || decide (p.1.1 = p.1.2) || p.2[ofBits p.1.1]?.getD false then none
  else some (Cslib.BitString.increment p.1.1, p.1.2)

example : step (([false, false], [true, true]), [false, true]) =
      some ([true, false], [true, true]) ∧
    step (([true, false], [true, true]), [false, true]) = none ∧
    step (([true, true], [false, false]), []) = none := by decide

theorem step_inSpace :
    ComputableInSpaceWithOutput step (encProd encReg encBits) (encSilentOption encReg) budget := by
  have hreg := budget_registers (encR := encReg) (encA := encBits) (Bs := budget) (.refl _)
  have hbit : ComputableInSpaceWithOutput
      (fun p : (List Bool × List Bool) × List Bool => p.2[ofBits p.1.1]?)
      (encProd encReg encBits) (encSilentOption encBool) budget :=
    budget_inputBit (budget_ofBits hreg.fst') (.refl _)
  space [step]

example {α : Type} (encA : α ↪ List Bool) (test : α → List Bool → Bool)
    (htest : ComputableInSpaceWithOutput (fun p : List Bool × α => test p.2 p.1)
      (encProd encBits encA) encBool
      fun p => (encBits p.1).length + Nat.log2 (encA p.2).length) :
    ComputableInSpaceWithOutput (fun p : List Bool × α => !(test p.2 p.1))
      (encProd encBits encA) encBool
      fun p => (encBits p.1).length + Nat.log2 (encA p.2).length := by
  have hlen := budget_inputLength (encR := encBits) (encA := encA)
    (Bs := fun p => (encBits p.1).length + Nat.log2 (encA p.2).length) (.refl _)
  space

example {S : List Bool → ℕ} : ComputableInSpaceWithOutput
    (fun p : (List Bool × List Bool) × List Bool => (Cslib.BitString.increment p.1.1, p.1.2))
    (encProd encReg encBits) encReg
    fun p => (encReg p.1).length + S p.2 + Nat.log2 (encBits p.2).length := by
  space

example {g : List Bool × List Bool → ℕ}
    (hg : ComputableInSpaceWithOutput g (encProd encBits encBits) encUnary
      fun q => (encBits q.1).length + Nat.log2 (encBits q.2).length) :
    ComputableInSpaceWithOutput
      (fun p : (List Bool × List Bool) × List Bool => (p.1.2 ++ p.1.1, g (p.1.1, p.2)))
      (encProd encReg encBits) (encProd encBits encNat) budget := by
  have hsub := budget_subst (encR := encReg) (Bs := budget) hg
    ((ComputableInLogSpace.fst encBits encBits).comp' (.fst encReg encBits)) (.refl _)
    (.of_le fun p => by simp only [budget, length_encProd]; omega)
  space

example : ComputableInSpaceWithOutput
    (fun p : ℕ × List Bool => (List.replicate p.1 false, p.2.length, 7))
    (encProd encUnary encBits) (encProd encBits (encProd encNat encNat))
    fun p => (encUnary p.1).length + Nat.log2 (encBits p.2).length := by
  have hlen :
    ComputableInSpaceWithOutput (fun p : ℕ × List Bool => p.2.length) (encProd encUnary encBits)
      encNat fun p => (encUnary p.1).length + Nat.log2 (encBits p.2).length :=
    budget_inputLength (.refl _)
  space

-- The registers are not available under a budget that does not cover them.
example (_S : ℕ × List Bool → ℕ) : True := by
  fail_if_success
    have :
      ComputableInSpaceWithOutput (fun p : ℕ × List Bool => p.1 + 1) (encProd encNat encBits) encNat
        _S := by space
  trivial

end SpaceContextTest

namespace SpaceIndexedLists

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

variable {α : Type} {encIn : α ↪ List Bool} {S : α → ℕ}
  {l : α → List ℕ} {i j v : α → ℕ}

example (hl : ComputableInSpaceWithOutput l encIn (encList encNat) S)
    (hi : ComputableInSpaceWithOutput i encIn encNat S)
    (hj : ComputableInSpaceWithOutput j encIn encNat S)
    (hv : ComputableInSpaceWithOutput v encIn encNat S) :
    ComputableInSpaceWithOutput (fun x => (l x).getD (i x) 0) encIn encNat S ∧
    ComputableInSpaceWithOutput (fun x => (l x).set (i x) (v x)) encIn (encList encNat) S ∧
    ComputableInSpaceWithOutput (fun x => (l x).set (i x) ((l x).getD (j x) 0))
      encIn (encList encNat) S :=
  ⟨by space, by space, by space⟩

/--
No theorems found for `i` in order to prove
`ComputableInSpaceWithOutput (fun a => i a) encIn encNat S`
-/
#guard_msgs (whitespace := lax, substring := true) in
example (hl : ComputableInSpaceWithOutput l encIn (encList encNat) S)
    (hv : ComputableInSpaceWithOutput v encIn encNat S) :
    ComputableInSpaceWithOutput (fun x => (l x).set (i x) (v x)) encIn (encList encNat) S := by
  space

end SpaceIndexedLists
