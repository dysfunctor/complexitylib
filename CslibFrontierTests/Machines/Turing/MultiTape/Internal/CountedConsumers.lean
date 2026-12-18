/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.GenericRAM.Native.Combinators
import CslibFrontier.Computability.Machines.ReadMachine.Tidy
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Id

/-! # Native certificates, counted constructors, and zero-cost stopped read-machine simulation -/

set_option linter.privateModule false

namespace CslibFrontierTests.Internal.CountedConsumers
open Turing Turing.MultiTapeTM Cslib.GenericRAM

private noncomputable def nativeId : NativeCertificate (fun n : ℕ => n) encNat encNat :=
  .linear (.of_eq fun _ => rfl)

private noncomputable def countedId := NativeCertificate.iterate nativeId nativeId nativeId

-- Zero includes the final stopping round; positive counters include every trajectory state.
example :
    (countedId.time 0 = 1 ∧ countedId.space 0 = 0) ∧
    (countedId.time 1 = 14 ∧ countedId.space 1 = 5) ∧
    (countedId.time 2 = 43 ∧ countedId.space 2 = 10) ∧
    ComputableInOWithOutput (fun n : ℕ => n) encNat encNat countedId.time countedId.space := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  refine countedId.computes.of_enc_eq (g := fun n : ℕ => n) fun n => ?_
  change encNat n = encNat ((id : ℕ → ℕ)^[n] n)
  simp only [Function.iterate_id, id_eq]

private def unitWord : Unit ↪ List Bool :=
  ⟨fun _ => [], by intro a b _; cases a; cases b; rfl⟩

/-- A genuinely stopped read machine, with no requested address or emitted output. -/
private def stopped : ReadMachine Unit where
  init := ()
  halt _ := true
  addr _ := none
  step _ _ := ((), [])

-- The existing state formulas still charge framing and the binary head position.
example :
    stopped.toStepMachine.init = ((), 1) ∧
    stopped.toStepMachine.halt ((), 0) = true ∧
    stopped.toStepMachine.step ((), 0) none = ⟨((), 0), 0, []⟩ ∧
    ReadMachine.stateT unitWord (fun _ => 0) (fun _ => 0) ((), 0) = 36 ∧
    ReadMachine.stateS unitWord (fun _ => 0) ((), 0) = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- All three component certificates may have zero state-dependent bounds. -/
private theorem stoppedResource : stopped.toStepMachine.ResourceCertificate
    (encProd unitWord encNat)
    (ReadMachine.stateT unitWord (fun _ => 0) (fun _ => 0))
    (ReadMachine.stateS unitWord (fun _ => 0)) := by
  refine stopped.toStepMachine_resourceCertificate ?_ ?_ ?_
  · exact ComputableInOWithOutput.constZero true
  · exact ComputableInOWithOutput.constZero none
  · have h : ComputableInOWithOutput (fun _ : Unit × Bool => ((), ([] : List Bool)))
        (encProd unitWord encBool) (encProd unitWord encBits)
        (fun p => (encProd unitWord encBool p).length) (fun _ => 0) :=
      .constZero ((), [])
    exact h.mono 3 (fun _ => by change 2 ≤ 3; decide)
      (fun _ => by change 0 ≤ 3; decide)

/-! ## Native certificate output-charge accounting -/

private def word : List Bool ↪ List Bool := Function.Embedding.refl _

private theorem rawCopy : ComputableInTimeAndSpace (fun w : List Bool => w) word word
    (fun w => w.length + 1) (fun _ => 0) := computableInTimeAndSpace_id

private def copy : NativeCertificate (fun w : List Bool => w) word word :=
  .ofTimeAndSpace rawCopy

private theorem copyPolynomial : copy.IsPolynomial := by
  constructor
  · exact PolyBounded.of_forall_le 1 1 fun _ => by
      simp [copy, NativeCertificate.ofTimeAndSpace, word]
  · exact PolyBounded.of_forall_le 1 1 fun _ => by
      simp [copy, NativeCertificate.ofTimeAndSpace, word]

-- The certificate charges the output even when the raw machine has zero workspace.
example (w : List Bool) (n : ℕ) :
    copy.time w = w.length + 1 ∧
    copy.space w = 0 + (w.length + 1) ∧
    copy.space (List.replicate n true) = n + 1 ∧
    ComputableInPolyTime (fun w : List Bool => w) word word ∧
    (copy.comp copy).IsPolynomial :=
  ⟨rfl, rfl, by simp [copy, NativeCertificate.ofTimeAndSpace], copy.polyTime copyPolynomial,
    copy.comp_isPolynomial copy copyPolynomial copyPolynomial⟩

end CslibFrontierTests.Internal.CountedConsumers
