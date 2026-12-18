/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Quantum

/-!
# Classical advice for quantum word tests

Fix the advice before drawing the challenge. The same advice is supplied in both games.
The framing of the first word costs twice its length plus one bit. Thus a concrete circuit
bound on the paired ensembles must cover the combined length, even if the challenge is short.

The game takes the output law of a test. This separates the advice convention from the choice
of machine model. For a native circuit family the test is `NativeQuantum.test`. The concrete
bound below uses the existing native quantum game with its four resource bounds.

## Main definitions

* `advisedEnsemble` prefixes each word with the classical advice for that parameter.
* `Game.WithClassicalAdvice` compares two ensembles using one fixed test and advice family.

## Main results

* `NativeQuantum.SupportsLength.advised` charges the exact framing overhead.
* `NativeQuantum.withClassicalAdvice_of_within` derives negligible advantage from concrete
  circuit bounds on the paired ensembles.
-/

public noncomputable section

namespace Cslib.Crypto

open Turing.MultiTapeTM Quantum
open scoped NNReal

/-- Prepend a fixed classical word to each challenge using the product encoding. -/
@[expose] def advisedEnsemble (X : ℕ → PMF (List Bool)) (a : ℕ → List Bool)
    (n : ℕ) : PMF (List Bool) :=
  (X n).map fun x => encProd encBits encBits (a n, x)

/-- The two experiments supply the same length-bounded advice to one fixed word test.
The advice family need not be computable. This predicate fixes a test. The surrounding model
restricts which tests may be used, for example to `NativeQuantum.test` on a uniform family. -/
@[expose] def Game.WithClassicalAdvice (X Y : ℕ → PMF (List Bool))
    (test : ℕ → List Bool → Game) : Prop :=
  Game.Indistinguishable (Adversary := ℕ → List Bool)
    (fun a n => (X n).bind fun x => test n (encProd encBits encBits (a n, x)))
    (fun a n => (Y n).bind fun x => test n (encProd encBits encBits (a n, x)))
    (fun a => PolynomiallyBounded (fun n => (a n).length))

namespace NativeQuantum

variable {X Y : ℕ → PMF (List Bool)} {L : ℕ → ℕ}

/-- Exact support-length overhead for the framed advice prefix. -/
theorem SupportsLength.advised (h : SupportsLength X L) (a : ℕ → List Bool) :
    SupportsLength (advisedEnsemble X a) (fun n => 2 * (a n).length + 1 + L n) := by
  intro n w hw
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  simp only [length_encProd, encBits_apply]
  exact Nat.add_le_add_left (h n x hx) _

/-- A concrete native circuit bound for each polynomial-length advice family suffices.
The circuit description, qubit, gate and query schedules are all charged on the paired input.
No efficiency condition is placed on producing the advice. -/
theorem withClassicalAdvice_of_within
    (hL : PolynomiallyBounded L)
    {ε : ℕ → OracleCircuit.Resources → ℝ≥0}
    (h : ∀ a : ℕ → List Bool, PolynomiallyBounded (fun n => (a n).length) →
      IndistinguishableWithin (advisedEnsemble X a) (advisedEnsemble Y a)
        (fun n => 2 * (a n).length + 1 + L n) ε)
    (hneg : ∀ qubits gates queries descriptionBits : ℕ → ℕ,
      PolynomiallyBounded qubits → PolynomiallyBounded gates → PolynomiallyBounded queries →
      PolynomiallyBounded descriptionBits →
      Negligible (fun n => ε n ⟨qubits n, gates n, queries n, descriptionBits n⟩))
    (family : UniformOracleCircuitFamily) :
    Game.WithClassicalAdvice X Y (test family) := by
  intro a ha
  have length := (((PolynomiallyBounded.const 2).mul ha).add (PolynomiallyBounded.const 1)).add hL
  have hi := ComputationallyIndistinguishable.of_within (h a ha) length hneg
  simpa only [distinguishingGame_eq_bind, advisedEnsemble, PMF.bind_map, Function.comp_def] using
    computationallyIndistinguishable_iff.mp hi family

end NativeQuantum
end Cslib.Crypto
