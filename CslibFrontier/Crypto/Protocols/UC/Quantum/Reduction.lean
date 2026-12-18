/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds

/-!
# Quantum UC emulation up to explicit reductions

Budgets count calls, and one arbitrary unitary is one call, so the participants of
`CslibFrontier.Crypto.Protocols.UC.Quantum.Security` are computationally unbounded, and the error
of `QEmulatesWithin` cannot contain a computational term such as the advantage against
Module-LWE. This module adds such terms: the error of `QEmulatesUpTo` may contain the advantage of
exhibited reduction machines in explicit hardness games.

* A hardness game `QGame` is two closed worlds, `left` and `right`, with one interface. A
  distinguisher is an environment of that interface, and its advantage is `QGame.adv`.
* A reduction to a game `G` (`QReduction`, and `QExecReduction` for the UC execution) is a machine
  family that imports `G`'s port and exports an interface of environments.
  `QEnvironmentOn.linkWith` links an environment with a reduction into a distinguisher for `G`.
  Its advantage is that of the environment against the reduction composed with each world of the
  game (`QGame.adv_linkWith`): a hybrid world that contains a game is literally `R.comp G.left`.
* `QEmulatesUpTo π φ g ε Gs sim red r` is the condition of `QEmulatesWithin` with one simulator
  per adversary, `sim A`, and an error `ε pA pZ κ` plus, for each game `Gs j`, the advantage of
  the environment linked with the designated reduction `red A j`. Each reduction has
  per-activation budget `r (κ + pA κ)`.

The simulator and the reductions are parameters, not existentials. Budgets do not measure
computation, so an existential reduction could break its game by exhaustive search, and an
existential simulator could do the same inside a reduction applied to it.
The linked distinguisher has an explicit call bound
(`QEnvironmentOn.linkWith_polyBounded`). Its running time also depends on the implementations
of the environment and reduction.

An asymptotic layer, which would discharge the `QGame.adv` terms against quantum polynomial-time
distinguishers, is future work. It needs a cost model on device operations, such as a gate set.

## Main definitions

* `QGame`, `QGame.adv`: hardness games and the advantage against them.
* `QReduction`, `QExecReduction`, `QReduction.cast`, `QReduction.append`: reductions to a game, and
  to a family of games.
* `QEnvironmentOn.linkWith`: an environment linked with a reduction, as a distinguisher.
* `QSimulatorMap`, `QReductionMap`: the designated simulators and reductions, one for every
  adversary.
* `QEmulatesUpTo`, `QRealizesUpTo`: emulation and realization up to explicit reductions.

## Main results

* `QGame.adv_linkWith`: the advantage of a linked environment is the environment's advantage in
  telling the reduction composed with the left world from the reduction composed with the right.
* `QEnvironmentOn.linkWith_polyBounded`: the budget of a linked environment.
* `QEmulatesUpTo.mono`, `QEmulatesUpTo.refl`, `QEmulatesUpTo.trans`: monotonicity in the error,
  reflexivity and transitivity, with the games of the two steps appended.
* `QEmulatesUpTo.zero_iff`, `QEmulatesUpTo.toQEmulatesWithin`: with no games, `QEmulatesUpTo` is
  `QEmulatesWithin` with one simulator per adversary, as classical `Computational.Witness`, so it
  implies `QEmulatesWithin`. The converse is not claimed: the simulator of `QEmulatesWithin` may
  depend on the adversary's budget.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped NNReal

/-! ### Hardness games -/

/-- A hardness game: two closed worlds with one interface, `left` and `right`. A distinguisher is
an environment of the interface (`QEnvironmentOn G.L G.spec`); it tries to tell the two worlds
apart (`QGame.adv`). The port has the queries `ι` and the replies `spec`, and a call of the query
`q` lends `L κ q` wires of the caller. Each world is a `QWorld` of the interface: a closed quantum
machine with its own register, as the closed system of an execution is (`execWorld`). The
interface is part of the game, so that a family `Gs : Fin m → QGame` may hold games with different
interfaces.

Module-LWE is an example: each world is the lift (`QMachine.ofMachine`) of a classical
functionality with a `challenge` port, which samples at `init` the public matrix together with
noisy products (`left`) or uniform vectors (`right`) and returns them when challenged. An oracle
offered beside the samples adds more ports.

A caller with finitely many wires cannot call a port with an infinite loan type. When stating a
hardness assumption, require finite loans for all intended queries. In an emulation bound,
restricting access this way can only make the required upper bound harder to establish. -/
structure QGame : Type 1 where
  /-- The queries of the game's port. -/
  ι : Type
  /-- The replies of the game's port. -/
  spec : ι → Type
  /-- What a call of each query lends, at each security parameter. -/
  L : ℕ → ι → Type
  /-- The left world. -/
  left : QWorld L spec
  /-- The right world. -/
  right : QWorld L spec

/-- The advantage of the distinguisher `D` against the game `G`, at security parameter `κ` and
input `z`: `D`'s program run against the left world and against the right world, from `D`'s initial
state, with the world's register in `|0⟩`. It is the distance of the two worlds
(`QGame.adv_eq_dist`). -/
@[expose] noncomputable def QGame.adv (G : QGame) (D : QEnvironmentOn G.L G.spec) (κ : ℕ)
    (z : List Bool) : ℝ≥0 :=
  G.left.dist G.right D κ z

/-- The advantage against a game is the distance of its two worlds. -/
theorem QGame.adv_eq_dist (G : QGame) (D : QEnvironmentOn G.L G.spec) (κ : ℕ) (z : List Bool) :
    G.adv D κ z = G.left.dist G.right D κ z :=
  rfl

/-! ### Reductions -/

/-- A reduction to the game `G` for the interface `S`, whose calls lend `L`: for every security
parameter and set of corrupted parties, a quantum machine with register `Reg κ` that answers the
queries of `S` by calling the port of `G`. Linked below an environment of `S`, it is a distinguisher
for `G` (`QEnvironmentOn.linkWith`). The register is part of the reduction, as in `QAdversary`. -/
structure QReduction (n : ℕ) (G : QGame) {ι : Type} (L : ℕ → ι → Type) (S : ι → Type) :
    Type 1 where
  /-- The register at each security parameter. -/
  Reg : ℕ → Type
  /-- The positions of its wires. -/
  [wires : ∀ κ, Wires (Reg κ)]
  /-- The machine at each security parameter and set of corrupted parties. -/
  machine : (κ : ℕ) → Finset (Fin n) → QMachine (Reg κ) (G.L κ) G.spec (L κ) S

attribute [instance] QReduction.wires

instance {n : ℕ} {G : QGame} {ι : Type} {L : ℕ → ι → Type} {S : ι → Type} :
    CoeFun (QReduction n G L S)
      (fun R => (κ : ℕ) → Finset (Fin n) → QMachine (R.Reg κ) (G.L κ) G.spec (L κ) S) :=
  ⟨QReduction.machine⟩

/-- A reduction for the UC execution: it exports the interface of the execution to the
environment, the party port lending `LP` and the adversary lending `LAdv`, as `QEnvironment`. -/
abbrev QExecReduction (n : ℕ) (In Out AdvQ AdvR : Type) (LP : ℕ → Fin n × In → Type)
    (LAdv : ℕ → AdvQ → Type) (G : QGame) : Type 1 :=
  QReduction n G (fun κ => Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR)

variable {n : ℕ} {ι : Type} {L : ℕ → ι → Type} {S : ι → Type}

/-- A reduction to the game `G` as a reduction to an equal game `G'`. A family of games built by
`Fin.append` equals its parts only propositionally (`Fin.append_left`), so reductions to the parts
are transported along those equalities (`QReduction.append`). -/
@[expose] def QReduction.cast {G G' : QGame} (h : G = G') (R : QReduction n G L S) :
    QReduction n G' L S :=
  h ▸ R

/-- A transported reduction has the budgets of the reduction. -/
theorem QReduction.isBounded_cast {G G' : QGame} (h : G = G') (R : QReduction n G L S) (κ : ℕ)
    (C : Finset (Fin n)) (t : ℕ) : ((R.cast h) κ C).IsBounded t ↔ (R κ C).IsBounded t := by
  subst h
  rfl

/-- Reductions to the games `Gs₁` and to the games `Gs₂`, as reductions to the appended family
`Fin.append Gs₁ Gs₂`. -/
@[expose] def QReduction.append {m₁ m₂ : ℕ} {Gs₁ : Fin m₁ → QGame} {Gs₂ : Fin m₂ → QGame}
    (R₁ : (j : Fin m₁) → QReduction n (Gs₁ j) L S)
    (R₂ : (j : Fin m₂) → QReduction n (Gs₂ j) L S) :
    (j : Fin (m₁ + m₂)) → QReduction n (Fin.append Gs₁ Gs₂ j) L S :=
  fun j => Fin.addCases (motive := fun j => QReduction n (Fin.append Gs₁ Gs₂ j) L S)
    (fun j => (R₁ j).cast (Fin.append_left Gs₁ Gs₂ j).symm)
    (fun j => (R₂ j).cast (Fin.append_right Gs₁ Gs₂ j).symm) j

section Append

variable {m₁ m₂ : ℕ} {Gs₁ : Fin m₁ → QGame} {Gs₂ : Fin m₂ → QGame}
  (R₁ : (j : Fin m₁) → QReduction n (Gs₁ j) L S) (R₂ : (j : Fin m₂) → QReduction n (Gs₂ j) L S)

/-- On the first family, the appended reductions are the first reductions, transported. -/
theorem QReduction.append_left (j : Fin m₁) :
    QReduction.append R₁ R₂ (Fin.castAdd m₂ j) = (R₁ j).cast (Fin.append_left Gs₁ Gs₂ j).symm :=
  Fin.addCases_left j

/-- On the second family, the appended reductions are the second reductions, transported. -/
theorem QReduction.append_right (j : Fin m₂) :
    QReduction.append R₁ R₂ (Fin.natAdd m₁ j) = (R₂ j).cast (Fin.append_right Gs₁ Gs₂ j).symm :=
  Fin.addCases_right j

end Append

/-! ### Linking an environment with a reduction -/

/-- The environment `Z` linked with the reduction `R` for the corrupted parties `C`: a distinguisher
for the game of `R`. Its register is `Z`'s beside `R`'s, its initial state is `Z`'s with `R`'s
register appended in `|0⟩`, and its program is `Z`'s, linked against `R` hosted below `Z`'s
wires. -/
@[expose] noncomputable def QEnvironmentOn.linkWith {G : QGame} (Z : QEnvironmentOn L S)
    (R : QReduction n G L S) (C : Finset (Fin n)) : QEnvironmentOn G.L G.spec where
  Reg κ := Z.Reg κ ⊕ R.Reg κ
  wires _ := inferInstance
  init κ z := zeroExtend (Z.init κ z) (Wires.card (R.Reg κ))
  prog κ z := ((R κ C).host (Z.Reg κ)).link (Z κ z)

/-- **The advantage of a linked environment**: the advantage of `Z` linked with `R` against `G` is
the advantage of `Z` in telling `R` composed with the left world from `R` composed with the right
world. -/
theorem QGame.adv_linkWith (G : QGame) (Z : QEnvironmentOn L S) (R : QReduction n G L S)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    G.adv (Z.linkWith R C) κ z =
      Game.advantage (((R κ C).comp (G.left κ)).run (Z κ z) (Z.init κ z))
        (((R κ C).comp (G.right κ)).run (Z κ z) (Z.init κ z)) := by
  rw [QMachine.run_comp, QMachine.run_comp]
  rfl

/-- A transported reduction gives the advantage of the reduction. -/
theorem QGame.adv_linkWith_cast {G G' : QGame} (h : G = G') (Z : QEnvironmentOn L S)
    (R : QReduction n G L S) (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    G'.adv (Z.linkWith (R.cast h) C) κ z = G.adv (Z.linkWith R C) κ z := by
  subst h
  rfl

/-- The advantages against an appended family of games are those against its parts. -/
theorem QGame.sum_adv_linkWith_append {m₁ m₂ : ℕ} {Gs₁ : Fin m₁ → QGame} {Gs₂ : Fin m₂ → QGame}
    (Z : QEnvironmentOn L S) (R₁ : (j : Fin m₁) → QReduction n (Gs₁ j) L S)
    (R₂ : (j : Fin m₂) → QReduction n (Gs₂ j) L S) (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    ∑ j, (Fin.append Gs₁ Gs₂ j).adv (Z.linkWith (QReduction.append R₁ R₂ j) C) κ z =
      ∑ j, (Gs₁ j).adv (Z.linkWith (R₁ j) C) κ z + ∑ j, (Gs₂ j).adv (Z.linkWith (R₂ j) C) κ z := by
  rw [Fin.sum_univ_add]
  simp only [QReduction.append_left, QReduction.append_right, QGame.adv_linkWith_cast]

/-- **The budget of a linked environment**, as `QMachine.isQueryBounded_host_link`: an environment
with total budget `pZ`, linked with a reduction whose activations make at most `p` calls, makes at
most `p + pZ * (p + 1)` calls. -/
theorem QEnvironmentOn.linkWith_polyBounded {G : QGame} {Z : QEnvironmentOn L S}
    {R : QReduction n G L S} {C : Finset (Fin n)} {pZ p : Polynomial ℕ} (hZ : Z.PolyBounded pZ)
    (hR : ∀ κ, (R κ C).IsBounded (p.eval κ)) :
    (Z.linkWith R C).PolyBounded (p + pZ * (p + 1)) := fun κ z => by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
  exact QMachine.isQueryBounded_host_link (hR κ) (hZ κ z)

/-! ### Emulation up to explicit reductions -/

variable {In Out AdvQ AdvR NetQ NetR NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ : Type}
  {O O₁ O₂ O₃ : ℕ → Type} [∀ κ, Wires (O κ)] [∀ κ, Wires (O₁ κ)] [∀ κ, Wires (O₂ κ)]
  [∀ κ, Wires (O₃ κ)] {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
  {LN₁ : ℕ → NetQ₁ → Type} {LN₂ : ℕ → NetQ₂ → Type} {LN₃ : ℕ → NetQ₃ → Type}

/-- A simulator map from the adversaries of one network interface to those of another: for every
adversary interface `AdvQ`, `AdvR`, `LAdv`, an adversary of the second network interface for each
adversary of the first, with the same adversary interface. -/
abbrev QSimulatorMap (n : ℕ) (In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type) (LP : ℕ → Fin n × In → Type)
    (LN₁ : ℕ → NetQ₁ → Type) (LN₂ : ℕ → NetQ₂ → Type) : Type 1 :=
  ∀ {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type},
    QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv →
      QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LP LN₂ LAdv

/-- A reduction map for the games `Gs`: for every adversary of the network interface and every
`j`, a reduction to the game `Gs j` for the execution's interface with that adversary. -/
abbrev QReductionMap (n : ℕ) (In Out NetQ NetR : Type) (LP : ℕ → Fin n × In → Type)
    (LN : ℕ → NetQ → Type) {m : ℕ} (Gs : Fin m → QGame) : Type 1 :=
  ∀ {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type},
    QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv →
      (j : Fin m) → QExecReduction n In Out AdvQ AdvR LP LAdv (Gs j)

/-- Concrete quantum UC emulation up to explicit reductions: protocol `π` emulates protocol `φ`
with simulator overhead `g`, error `ε`, games `Gs`, simulator map `sim`, reduction map `red` and
reduction overhead `r`. For every quantum adversary `A` with per-activation budget `pA`, the
designated simulator `sim A` has a per-activation budget `pS ≤ g (κ + pA κ)`, every designated
reduction `red A j` has per-activation budget `r (κ + pA κ)`, and every quantum environment `Z`
with budget `pZ`, whatever the corrupted parties `C` and its input, distinguishes `(π, A)` from
`(φ, sim A)` with advantage at most `ε pA pZ κ` plus, for each game `Gs j`, the advantage of `Z`
linked with `red A j` against `Gs j`. The lending types are finite, as in `QEmulatesWithin`.

The simulator and the reductions are parameters, not existentials. Budgets count calls, and one
arbitrary unitary is one call, so they do not measure computation. A reduction chosen by `∃` could
therefore break its game by exhaustive search, which would make the notion vacuous, and a simulator
chosen by `∃` could do the same inside a reduction applied to it (as in `QEmulatesUpTo.trans`).
The linked distinguisher satisfies the call bound of `QEnvironmentOn.linkWith_polyBounded`.
Discharging the
game advantages against quantum polynomial-time distinguishers also requires a computational cost
model for the implementations.

*Source.* None: there is no source for this definition in `references.bib`. It is the concrete
security pattern of game-based proofs, a bound by the advantages of explicit reductions in explicit
hardness games, applied to `QEmulatesWithin`.

*Status.* This relation takes the games as parameters. To obtain a security bound, the caller
must bound the linked distinguishers’ advantages in those specific games. With no games, it is
`QEmulatesWithin` with one simulator per adversary, as classical `Computational.Witness`
(`QEmulatesUpTo.zero_iff`), so it implies `QEmulatesWithin` (`QEmulatesUpTo.toQEmulatesWithin`).
It is not equivalent to `QEmulatesWithin`: there the simulator may depend on the adversary's
budget `pA`, here it may not. It is reflexive and transitive (`QEmulatesUpTo.refl`,
`QEmulatesUpTo.trans`). Quantum composition is not established here. -/
-- The `Finite` instances are guards: they restrict the notion to callable ports.
@[expose, nolint unusedArguments]
def QEmulatesUpTo [∀ κ x, Finite (LP κ x)] [∀ κ q, Finite (LN₁ κ q)] [∀ κ q, Finite (LN₂ κ q)]
    (π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁) (φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) {m : ℕ}
    (Gs : Fin m → QGame) (sim : QSimulatorMap n In Out NetQ₁ NetR₁ NetQ₂ NetR₂ LP LN₁ LN₂)
    (red : QReductionMap n In Out NetQ₁ NetR₁ LP LN₁ Gs) (r : Polynomial ℕ) : Prop :=
  ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) [∀ κ q, Finite (LAdv κ q)]
    (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv) (pA : Polynomial ℕ),
    A.PolyBounded pA →
    ∃ pS : Polynomial ℕ, (sim A).PolyBounded pS ∧ SimPolyBound g pA pS ∧
      (∀ (j : Fin m) (κ : ℕ) (C : Finset (Fin n)),
        (red A j κ C).IsBounded ((r.comp (Polynomial.X + pA)).eval κ)) ∧
      ∀ (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (pZ : Polynomial ℕ),
        Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
          qAdvantage π φ A (sim A) C Z κ z ≤
            ε pA pZ κ + ∑ j, (Gs j).adv (Z.linkWith (red A j) C) κ z

/-- Concrete quantum UC realization up to explicit reductions: protocol `π` emulates the ideal
protocol of the quantum ideal functionality `F` (`QIdealFunctionality.toQProtocol`) up to the
reductions `red` to the games `Gs`, as `QRealizesWithin` is `QEmulatesWithin` of the ideal
protocol. The backdoor lending `LB` is finite.

*Source.* None: there is no source for this definition in `references.bib`. It is
`QEmulatesUpTo` of an ideal protocol.

*Status.* This specializes the same parameterized reduction relation to an ideal protocol. -/
abbrev QRealizesUpTo {BackQ BackR : Type} {LB : ℕ → BackQ → Type} [∀ κ x, Finite (LP κ x)]
    [∀ κ q, Finite (LN κ q)] [∀ κ q, Finite (LB κ q)] (π : QProtocol n In Out NetQ NetR O LP LN)
    (F : QIdealFunctionality n In Out BackQ BackR LP LB) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) {m : ℕ} (Gs : Fin m → QGame)
    (sim : QSimulatorMap n In Out NetQ NetR BackQ BackR LP LN LB)
    (red : QReductionMap n In Out NetQ NetR LP LN Gs) (r : Polynomial ℕ) : Prop :=
  QEmulatesUpTo π F.toQProtocol g ε Gs sim red r

namespace QEmulatesUpTo

variable [∀ κ x, Finite (LP κ x)] [∀ κ q, Finite (LN κ q)] [∀ κ q, Finite (LN₁ κ q)]
  [∀ κ q, Finite (LN₂ κ q)] [∀ κ q, Finite (LN₃ κ q)]

/-- A larger error bound is still an error bound. -/
theorem mono {π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁}
    {φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂} {g r : Polynomial ℕ}
    {ε ε' : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} {m : ℕ} {Gs : Fin m → QGame}
    {sim : QSimulatorMap n In Out NetQ₁ NetR₁ NetQ₂ NetR₂ LP LN₁ LN₂}
    {red : QReductionMap n In Out NetQ₁ NetR₁ LP LN₁ Gs}
    (h : QEmulatesUpTo π φ g ε Gs sim red r) (hε : ∀ pA pZ κ, ε pA pZ κ ≤ ε' pA pZ κ) :
    QEmulatesUpTo π φ g ε' Gs sim red r := by
  intro AdvQ AdvR LAdv _ A pA hA
  obtain ⟨pS, hS, hSg, hR, hadv⟩ := h AdvQ AdvR LAdv A pA hA
  exact ⟨pS, hS, hSg, hR, fun C Z pZ hZ κ z =>
    (hadv C Z pZ hZ κ z).trans (add_le_add (hε pA pZ κ) le_rfl)⟩

section Zero

variable {π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁}
  {φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂} {g r : Polynomial ℕ}
  {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} {Gs : Fin 0 → QGame}
  {sim : QSimulatorMap n In Out NetQ₁ NetR₁ NetQ₂ NetR₂ LP LN₁ LN₂}
  {red : QReductionMap n In Out NetQ₁ NetR₁ LP LN₁ Gs}

/-- **No games is one simulator per adversary**: with no games, `QEmulatesUpTo` is
`QEmulatesWithin` with one simulator per adversary, as classical `Computational.Witness`: the
simulator `sim A` serves every budget `pA` of `A`. In `QEmulatesWithin` the simulator may depend on
`pA`, so the two notions are not claimed equivalent. -/
theorem zero_iff :
    QEmulatesUpTo π φ g ε Gs sim red r ↔
      ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) [∀ κ q, Finite (LAdv κ q)]
        (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv) (pA : Polynomial ℕ),
        A.PolyBounded pA →
        ∃ pS : Polynomial ℕ, (sim A).PolyBounded pS ∧ SimPolyBound g pA pS ∧
          ∀ (C : Finset (Fin n)) (Z : QEnvironment n In Out AdvQ AdvR LP LAdv)
            (pZ : Polynomial ℕ), Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
              qAdvantage π φ A (sim A) C Z κ z ≤ ε pA pZ κ := by
  constructor
  · intro h AdvQ AdvR LAdv _ A pA hA
    obtain ⟨pS, hS, hSg, -, hadv⟩ := h AdvQ AdvR LAdv A pA hA
    exact ⟨pS, hS, hSg, fun C Z pZ hZ κ z => by simpa using hadv C Z pZ hZ κ z⟩
  · intro h AdvQ AdvR LAdv _ A pA hA
    obtain ⟨pS, hS, hSg, hadv⟩ := h AdvQ AdvR LAdv A pA hA
    exact ⟨pS, hS, hSg, fun j => j.elim0, fun C Z pZ hZ κ z => by simpa using hadv C Z pZ hZ κ z⟩

/-- With an empty family of games, the designated simulator witnesses `QEmulatesWithin`.
The budget-independent simulator condition is characterized by `QEmulatesUpTo.zero_iff`. -/
theorem toQEmulatesWithin (h : QEmulatesUpTo π φ g ε Gs sim red r) : QEmulatesWithin π φ g ε := by
  intro AdvQ AdvR LAdv _ A pA hA
  obtain ⟨pS, hS, hSg, hadv⟩ := zero_iff.mp h AdvQ AdvR LAdv A pA hA
  exact ⟨sim A, pS, hS, hSg, hadv⟩

end Zero

/-- Every protocol emulates itself with zero error and no games: the adversary is its own
simulator. -/
theorem refl (π : QProtocol n In Out NetQ NetR O LP LN) {Gs : Fin 0 → QGame}
    {red : QReductionMap n In Out NetQ NetR LP LN Gs} {r : Polynomial ℕ} :
    QEmulatesUpTo π π Polynomial.X (fun _ _ _ => 0) Gs (fun A => A) red r :=
  zero_iff.mpr fun _ _ _ _ A pA hA => ⟨pA, hA, SimPolyBound.refl pA, fun C Z _ _ κ z =>
    le_of_eq (qAdvantage_self π A C Z κ z)⟩

/-- Transitivity of quantum UC emulation up to explicit reductions, as `QEmulatesWithin.trans`.
The simulator is the second simulator applied to the first. The games are those of the two steps,
appended; the reductions to the first step's games are the first step's for the adversary, those
to the second step's games are the second step's for the first simulator. The errors add, the
second at the first simulator's budget bound, and the reduction overhead is
`r₁₂ + r₂₃.comp (X + g₁₂)`: the second step's reductions are budgeted from the first simulator's
budget, which is at most `g₁₂ (κ + pA κ)`. -/
theorem trans {π₁ : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁}
    {π₂ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂}
    {π₃ : QProtocol n In Out NetQ₃ NetR₃ O₃ LP LN₃}
    {g₁₂ g₂₃ r₁₂ r₂₃ : Polynomial ℕ} {ε₁₂ ε₂₃ : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    {m₁ m₂ : ℕ} {Gs₁₂ : Fin m₁ → QGame} {Gs₂₃ : Fin m₂ → QGame}
    {sim₁₂ : QSimulatorMap n In Out NetQ₁ NetR₁ NetQ₂ NetR₂ LP LN₁ LN₂}
    {sim₂₃ : QSimulatorMap n In Out NetQ₂ NetR₂ NetQ₃ NetR₃ LP LN₂ LN₃}
    {red₁₂ : QReductionMap n In Out NetQ₁ NetR₁ LP LN₁ Gs₁₂}
    {red₂₃ : QReductionMap n In Out NetQ₂ NetR₂ LP LN₂ Gs₂₃}
    (h₁₂ : QEmulatesUpTo π₁ π₂ g₁₂ ε₁₂ Gs₁₂ sim₁₂ red₁₂ r₁₂)
    (h₂₃ : QEmulatesUpTo π₂ π₃ g₂₃ ε₂₃ Gs₂₃ sim₂₃ red₂₃ r₂₃) :
    QEmulatesUpTo π₁ π₃ (g₂₃.comp (Polynomial.X + g₁₂))
      (fun pA pZ κ => ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ)
      (Fin.append Gs₁₂ Gs₂₃) (fun A => sim₂₃ (sim₁₂ A))
      (fun A => QReduction.append (red₁₂ A) (red₂₃ (sim₁₂ A)))
      (r₁₂ + r₂₃.comp (Polynomial.X + g₁₂)) := by
  intro AdvQ AdvR LAdv _ A pA hA
  obtain ⟨pS₂, hS₂, hS₂g, hR₁₂, hadv₁₂⟩ := h₁₂ AdvQ AdvR LAdv A pA hA
  let pMid := g₁₂.comp (Polynomial.X + pA)
  obtain ⟨pS₃, hS₃, hS₃g, hR₂₃, hadv₂₃⟩ :=
    h₂₃ AdvQ AdvR LAdv (sim₁₂ A) pMid (hS₂.mono hS₂g.le_eval_comp)
  have hbound : SimPolyBound (g₂₃.comp (Polynomial.X + g₁₂)) pA pS₃ :=
    SimPolyBound.trans (fun κ => by
      simp only [pMid, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl])
      hS₃g
  refine ⟨pS₃, hS₃, hbound, fun j κ C => ?_, fun C Z pZ hZ κ z => ?_⟩
  · beta_reduce
    cases j using Fin.addCases with
    | left j =>
      rw [QReduction.append_left, QReduction.isBounded_cast]
      refine (hR₁₂ j κ C).mono ?_
      simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
      exact Nat.le_add_right _ _
    | right j =>
      rw [QReduction.append_right, QReduction.isBounded_cast]
      refine (hR₂₃ j κ C).mono ?_
      simp only [pMid, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
      exact (r₂₃.eval_mono (Nat.add_le_add_right (Nat.le_add_right _ _) _)).trans
        (Nat.le_add_left _ _)
  · beta_reduce
    calc qAdvantage π₁ π₃ A (sim₂₃ (sim₁₂ A)) C Z κ z
        ≤ qAdvantage π₁ π₂ A (sim₁₂ A) C Z κ z +
            qAdvantage π₂ π₃ (sim₁₂ A) (sim₂₃ (sim₁₂ A)) C Z κ z :=
          qAdvantage_triangle π₁ π₂ π₃ A (sim₁₂ A) (sim₂₃ (sim₁₂ A)) C Z κ z
      _ ≤ (ε₁₂ pA pZ κ + ∑ j, (Gs₁₂ j).adv (Z.linkWith (red₁₂ A j) C) κ z) +
            (ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ +
              ∑ j, (Gs₂₃ j).adv (Z.linkWith (red₂₃ (sim₁₂ A) j) C) κ z) :=
          add_le_add (hadv₁₂ C Z pZ hZ κ z) (hadv₂₃ C Z pZ hZ κ z)
      _ = _ := by
          rw [QGame.sum_adv_linkWith_append]
          exact add_add_add_comm _ _ _ _

end QEmulatesUpTo

end Cslib.Crypto.Protocols.UC.Quantum
