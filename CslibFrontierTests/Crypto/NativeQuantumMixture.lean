/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Quantum.Mixture
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontierTests.Crypto.NativeQuantumIndistinguishability

/-! Ordinary-module clients of native mixture closure: exact unequal errors, cancellation,
circuit resource cap, and length-support failure boundary. -/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.NativeQuantum Cslib.Probability Cslib.Quantum
open CslibFrontierTests.NativeQuantumIndistinguishability
open scoped NNReal

namespace CslibFrontierTests.NativeQuantumMixture

private noncomputable abbrev bitEnsemble (b : Bool) : ℕ → PMF (List Bool) :=
  if b then trueEnsemble else falseEnsemble

private theorem distinguishingGame_bit (b : Bool) (n : ℕ) :
    distinguishingGame (bitEnsemble b) (bitFamily 0) n = PMF.pure b := by
  cases b <;> simp [bitEnsemble, distinguishingGame_true, distinguishingGame_false]

-- One branch has error one and the other has error zero.
example : IndistinguishableWithin
    (fun n => (PMF.uniformOfFintype Bool).bind (fun _ => trueEnsemble n))
    (fun n => (PMF.uniformOfFintype Bool).bind (fun b => bitEnsemble b n))
    (fun _ => 1) (fun _ _ => 1 / 2) := by
  have h (b : Bool) : IndistinguishableWithin trueEnsemble (bitEnsemble b)
      (fun _ => 1) (fun _ _ => if b then 0 else 1) := by
    refine ⟨supportsLength_trueEnsemble, ?_, fun n budget family _ => ?_⟩
    · cases b
      · exact supportsLength_falseEnsemble
      · exact supportsLength_trueEnsemble
    · cases b
      · exact Game.advantage_le_one _ _
      · exact (Game.advantage_self _).le
  simpa using IndistinguishableWithin.bind_uniformBool h

-- An actual uniform native circuit attains the averaged bound `1 / 2` at every security parameter.
example (n : ℕ) : Game.advantage
    (distinguishingGame
      (fun n => (PMF.uniformOfFintype Bool).bind (fun _ => trueEnsemble n)) (bitFamily 0) n)
    (distinguishingGame
      (fun n => (PMF.uniformOfFintype Bool).bind (fun b => bitEnsemble b n)) (bitFamily 0) n)
      = 1 / 2 := by
  simp only [distinguishingGame, PMF.bind_bind]
  change Game.advantage
    ((PMF.uniformOfFintype Bool).bind fun _ => distinguishingGame trueEnsemble (bitFamily 0) n)
    ((PMF.uniformOfFintype Bool).bind fun b =>
      distinguishingGame (bitEnsemble b) (bitFamily 0) n) = _
  simp only [distinguishingGame_true, distinguishingGame_bit, PMF.bind_const, PMF.bind_pure]
  rw [Game.advantage_pure_true_left]
  norm_num [Game.failProbability, PMF.uniformOfFintype_apply, ENNReal.toNNReal_ofNat]

-- Opposite branch gaps cancel to advantage `0` while each branch has advantage `1`.
example (n : ℕ) (b : Bool) :
    Game.advantage
        (distinguishingGame
          (fun n => (PMF.uniformOfFintype Bool).bind (fun b => bitEnsemble b n)) (bitFamily 0) n)
        (distinguishingGame
          (fun n => (PMF.uniformOfFintype Bool).bind (fun b => bitEnsemble (!b) n))
          (bitFamily 0) n) = 0 ∧
      Game.advantage (distinguishingGame (bitEnsemble b) (bitFamily 0) n)
        (distinguishingGame (bitEnsemble (!b)) (bitFamily 0) n) = 1 := by
  have hmix : ∀ k, (PMF.uniformOfFintype Bool).bind (fun b => bitEnsemble b k) =
      (PMF.uniformOfFintype Bool).bind (fun b => bitEnsemble (!b) k) := fun k => by
    ext x
    simp [PMF.bind_apply, PMF.uniformOfFintype_apply, add_comm]
  refine ⟨by rw [funext hmix, Game.advantage_self], ?_⟩
  cases b
  · simpa only [bitEnsemble, Bool.false_eq_true, ↓reduceIte, Bool.not_false] using
      (Game.advantage_comm _ _).trans (advantage_true_false n)
  · exact advantage_true_false n

-- The first-bit circuit has three gates and no oracle queries, and fits the common cap.
example (n : ℕ) : Game.WithinOracleCircuits (fun _ => 1) n
    ⟨2 * n + 3, 3, 0,
      max (encOracleCircuitDescription ((bitFamily 0).description n 0)).length
        (encOracleCircuitDescription ((bitFamily 0).description n 1)).length⟩
    (bitFamily 0) := by
  intro ℓ hℓ
  change ℓ ≤ 1 at hℓ
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hℓ with rfl | rfl
  · refine ⟨by dsimp [bitFamily, bitDescription]; omega, ?_, ?_, le_max_left _ _⟩ <;>
      simp [GateCode.swapCodes, GateCode.swapWireCodes, OracleCircuit.gateCount,
        OracleCircuit.queryCount, OracleGateCode.isQuery]
  · refine ⟨by dsimp [bitFamily, bitDescription]; omega, ?_, ?_, le_max_right _ _⟩ <;>
      simp [GateCode.swapCodes, GateCode.swapWireCodes, OracleCircuit.gateCount,
        OracleCircuit.queryCount, OracleGateCode.isQuery]

example (n : ℕ) : ¬ SupportsLengthAt
    (fun _ => (PMF.uniformOfFintype Bool).bind (fun b => PMF.pure [b])) (fun _ => 0) n := by
  intro h
  have hb := (supportsLengthAt_bind_iff _ _ _ _).mp h false
    (PMF.mem_support_uniformOfFintype false)
  simp [SupportsLengthAt] at hb

end CslibFrontierTests.NativeQuantumMixture
