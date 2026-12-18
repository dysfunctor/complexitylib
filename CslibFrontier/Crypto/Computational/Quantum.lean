/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Quantum

/-!
# Native quantum indistinguishability of word ensembles

A native quantum test is one `UniformOracleCircuitFamily`. At security parameter `n`, a challenge
word `x` is supplied through the existing classical input encoding `(1ⁿ, x)`. Every quantum-input
qubit starts in `|0⟩`; the generated circuit runs against the all-zero XOR oracle; its declared
output prefix is measured in the computational basis; and the first measured bit is the decision.
An empty output therefore rejects. `distinguishingGame` first samples the challenge and then runs
that test.

`ComputationallyIndistinguishable` requires negligible advantage for every such native family.
Generation is polynomial in the security parameter and challenge length. `IndistinguishableWithin`
bundles the common support-length contract `SupportsLength` for both ensembles with the concrete
qubit/gate/query/exact-description game bound against `Game.WithinOracleCircuits`, and
`ComputationallyIndistinguishable.of_within` converts those concrete bounds into the asymptotic
statement whenever the length bound is polynomial.

This is a no-advice, no-useful-oracle native submodel of the quantum attackers described in
[Boneh et al.][BonehEtAl2012], §2.1, p. 7. The exact generated gate set, zero initialization and
terminal measurement are part of the definition. No equivalence with every QPPT convention,
gate-approximation theorem, efficient quantum-advice preparation or QROM security is asserted.
The packaging and resource bridge are original formalization infrastructure.

## Main definitions

* `Cslib.Crypto.NativeQuantum.test`: run one native family on one classical word.
* `Cslib.Crypto.NativeQuantum.distinguishingGame`: sample an ensemble and run the test.
* `Cslib.Crypto.NativeQuantum.ComputationallyIndistinguishable`: negligible native quantum
  distinguishing advantage.
* `Cslib.Crypto.NativeQuantum.SupportsLength`: a common support-length contract.
* `Cslib.Crypto.NativeQuantum.IndistinguishableWithin`: concrete security requiring both ensembles
  to satisfy `SupportsLength` at `L` and bounding advantage against `Game.WithinOracleCircuits L`.

## Main results

* `Cslib.Crypto.NativeQuantum.computationallyIndistinguishable_iff`: characterize the native
  assumption by negligible advantage for every uniform circuit family.
* `Cslib.Crypto.NativeQuantum.ComputationallyIndistinguishable.of_within`: concrete-to-asymptotic
  transfer for polynomially bounded challenge lengths and native circuit resources.

## References

* [Boneh et al., *Random Oracles in a Quantum World*][BonehEtAl2012],
  arXiv:1008.0931v2, §2.1, p. 7.
-/

public section

namespace Cslib.Crypto.NativeQuantum

open Quantum
open scoped NNReal

/-- Run a native uniform quantum circuit on the classical challenge word. All quantum-input
qubits start in the zero basis state. The zero XOR oracle gives no useful oracle access. After
terminal basis measurement, the first output bit is the decision; an empty output rejects. -/
@[expose]
noncomputable def test (family : UniformOracleCircuitFamily) (n : ℕ) (x : List Bool) : Game :=
  (family.output n x (fun _ _ => false) (ket fun _ => false) (norm_ket _)).map
    (fun output => output.headD false)

/-- The native test is the measured output law mapped to its first bit. -/
theorem test_eq (family : UniformOracleCircuitFamily) (n : ℕ) (x : List Bool) :
    test family n x =
      (family.output n x (fun _ _ => false) (ket fun _ => false) (norm_ket _)).map
        (fun output => output.headD false) :=
  rfl

/-- Sample a challenge word from `X n`, then run the native quantum test on the entire word. -/
@[expose]
noncomputable def distinguishingGame (X : ℕ → PMF (List Bool))
    (family : UniformOracleCircuitFamily) (n : ℕ) : Game :=
  (X n).bind (test family n)

/-- The sampling form of the native distinguishing game. -/
theorem distinguishingGame_eq_bind (X : ℕ → PMF (List Bool))
    (family : UniformOracleCircuitFamily) (n : ℕ) :
    distinguishingGame X family n = (X n).bind (test family n) :=
  rfl

/-- Every word supported by ensemble `X` at security parameter `n` has length at most `L n`. -/
@[expose]
def SupportsLengthAt (X : ℕ → PMF (List Bool)) (L : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ x ∈ (X n).support, x.length ≤ L n

/-- A common length schedule bounds every supported word at every security parameter. -/
@[expose]
def SupportsLength (X : ℕ → PMF (List Bool)) (L : ℕ → ℕ) : Prop :=
  ∀ n, SupportsLengthAt X L n

/-- Both ensembles satisfy the declared challenge-length cap `L`, and every native uniform quantum
test whose generated circuits for inputs up to `L n` fit the four resource budgets has
distinguishing advantage at most `ε n budget`. -/
@[expose]
def IndistinguishableWithin (X Y : ℕ → PMF (List Bool)) (L : ℕ → ℕ)
    (ε : ℕ → OracleCircuit.Resources → ℝ≥0) : Prop :=
  SupportsLength X L ∧ SupportsLength Y L ∧
    Game.IndistinguishableWithin (distinguishingGame X) (distinguishingGame Y)
      (Game.WithinOracleCircuits L) ε

/-- Two word ensembles are computationally indistinguishable for native uniform quantum tests
with zero-initialized quantum input and no useful oracle. Circuit generation is polynomial in the
unary security parameter and the challenge length; no polynomial challenge-length bound is built
into this definition. -/
def ComputationallyIndistinguishable (X Y : ℕ → PMF (List Bool)) : Prop :=
  Game.Indistinguishable (distinguishingGame X) (distinguishingGame Y) (fun _ => True)

/-- Native quantum indistinguishability tests every uniform circuit family with the same
ensemble sampling and terminal decision convention. -/
theorem computationallyIndistinguishable_iff {X Y : ℕ → PMF (List Bool)} :
    ComputationallyIndistinguishable X Y ↔
      ∀ family, Negligible (fun n =>
        Game.advantage (distinguishingGame X family n) (distinguishingGame Y family n)) := by
  simp [ComputationallyIndistinguishable, Game.Indistinguishable]

/-- An ensemble is native-quantum computationally indistinguishable from itself. -/
theorem ComputationallyIndistinguishable.refl (X : ℕ → PMF (List Bool)) :
    ComputationallyIndistinguishable X X :=
  Game.Indistinguishable.refl _ _

/-- Swapping the ensembles preserves native quantum computational indistinguishability. -/
theorem ComputationallyIndistinguishable.symm {X Y : ℕ → PMF (List Bool)}
    (h : ComputationallyIndistinguishable X Y) : ComputationallyIndistinguishable Y X :=
  Game.Indistinguishable.symm h

/-- Native quantum computational indistinguishability is transitive. -/
theorem ComputationallyIndistinguishable.trans {X Y Z : ℕ → PMF (List Bool)}
    (hXY : ComputationallyIndistinguishable X Y)
    (hYZ : ComputationallyIndistinguishable Y Z) :
    ComputationallyIndistinguishable X Z :=
  Game.Indistinguishable.trans hXY hYZ

/-- Concrete bounds negligible along every componentwise polynomial resource schedule imply
native quantum computational indistinguishability when the declared challenge-length cap is
polynomially bounded. -/
theorem ComputationallyIndistinguishable.of_within
    {X Y : ℕ → PMF (List Bool)} {L : ℕ → ℕ}
    {ε : ℕ → OracleCircuit.Resources → ℝ≥0}
    (h : IndistinguishableWithin X Y L ε) (hL : PolynomiallyBounded L)
    (hneg : ∀ qubits gates queries descriptionBits : ℕ → ℕ,
      PolynomiallyBounded qubits → PolynomiallyBounded gates → PolynomiallyBounded queries →
      PolynomiallyBounded descriptionBits →
      Negligible (fun n => ε n ⟨qubits n, gates n, queries n, descriptionBits n⟩)) :
    ComputationallyIndistinguishable X Y :=
  Game.Indistinguishable.of_uniformOracleCircuits hL h.2.2 hneg

end Cslib.Crypto.NativeQuantum
