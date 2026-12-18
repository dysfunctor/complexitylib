/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.JointState

/-!
# Concrete-security (`Game.IndistinguishableWithin`) joint-state UC composition

This module equips Universal Composition with Joint State (JUC,
`CslibFrontier.Crypto.Protocols.UC.JointState`) with concrete `Game.IndistinguishableWithin`
transfers over arbitrary non-polynomial call-budget schedules (`ℕ → ℕ`) and explicit error surfaces
(`ℕ → ℕ → ℝ≥0`).

In particular, substituting a concrete realization `ρHat` of the lazy multi-session extension
`F.multiSessionProtocol (Fin m)` with single joint-proof error `ε_joint` into `ρ.toJoint` yields
concrete `Game.IndistinguishableWithin` emulation of `composeMulti ρ F.toProtocol` with factor-`1`
error `ε_joint` (no `m` factor) evaluated at the absorbed call budget.

## Model and scope

All theorems are steps toward Theorem 1 of [CanettiRabin2003] in the **statistical, call-bounded
port model** (#6043, #11047):
* Participants have unbounded local computation; computational polynomial-time execution and runtime
  UC bounds remain open in #11047.
* Corruptions are static (`C : Finset (Fin n)`), protocols have a fixed party count `n` and fixed
  session count `m`, and communication is pull-only without automatic session-ID adversary
  notifications (`JointState` module documentation).
* `ucWithinCalls` (`OracleComp.IsQueryBounded`) and `Machine.IsBounded` charge `1` per **external
  oracle query and private random sample** (unlike `ProbOracleComp.IsQueryBounded`).

## Main results

* `Cslib.Crypto.Protocols.UC.jointDemux_hybridSim_isBounded_at`: pointwise-at-`κ` concrete
  call-budget preservation for `jointDemux ∘ hybridSim` (alongside `toJoint_isBounded_at`,
  `jointDemux_isBounded_at`, and `jointMux_isBounded_at`).
* `Cslib.Crypto.Protocols.UC.compose_toJoint_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.compose_toJoint_indistinguishableWithin`: factor-`1` concrete JUC
  multi-session composition theorems without an `m`-factor loss.
* `Cslib.Crypto.Protocols.UC.compose_toJoint_to_emulatesWithin`,
  `Cslib.Crypto.Protocols.UC.compose_toJoint_to_emulates`: compatibility bridges with
  `EmulatesWithin` and `Emulates`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

variable {m n : ℕ}
variable {In Out NetQ NetR SubIn SubOut BackQ BackR NQ NR AdvQ AdvR : Type}

/-! ### Factor-`1` concrete JUC call budgets and multi-session composition -/

/-- Pointwise-at-`κ` concrete call-budget preservation for `jointDemux (hybridSim S_D)`. -/
theorem jointDemux_hybridSim_isBounded_at {κ qD : ℕ}
    {S_D : Adversary n
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (RoutedNetR SubOut BackR)}
    (hSD : ∀ C, (S_D κ C).IsBounded qD) :
    ∀ C,
      ((jointDemux (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (hybridSim S_D)) κ C).IsBounded (qD + 1) :=
  jointDemux_isBounded_at fun C => hybridSim_isBounded_at (hSD C)

/-- **Factor-`1` concrete JUC composition (dummy adversary, `multiSessionProtocol`):** in the
statistical, call-bounded, fixed-`n`-party, fixed-`m`-session, static-corruption, pull-only UC
model (#6043, #11047; step toward Theorem 1 of [CanettiRabin2003]), given any concrete
dummy-adversary realization `ρHat` of `F.multiSessionProtocol (Fin m)` with simulator `S_D` and
joint concrete error `ε_joint` under `ucWithinCalls`, substituting `ρHat` into `ρ.toJoint` yields
`Game.IndistinguishableWithin` against `composeMulti ρ F.toProtocol` with simulator
`jointDemux (hybridSim S_D)` and factor-`1` error
`fun κ qZ => ε_joint κ (ucAbsorbBound qZ (qρ κ))` (no `m` factor). -/
theorem compose_toJoint_dummy_indistinguishableWithin
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {ρHat : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR}
    {S_D : Adversary n
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (RoutedNetR SubOut BackR)}
    {qρ : ℕ → ℕ} {ε_joint : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hReal : Game.IndistinguishableWithin
      (ucDummyGame ρHat) (ucGame (F.multiSessionProtocol (Fin m)) S_D) ucWithinCalls ε_joint) :
    let S_j : Adversary n
        (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))
        (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut BackR)) :=
      jointDemux (hybridSim S_D)
    Game.IndistinguishableWithin
      (ucDummyGame (UC.compose ρ.toJoint ρHat))
      (ucGame (UC.composeMulti ρ F.toProtocol) S_j)
      ucWithinCalls (fun κ qZ => ε_joint κ (ucAbsorbBound qZ (qρ κ))) := by
  have hComp :=
    compose_dummy_indistinguishableWithin (fun κ => toJoint_isBounded_at (hρ κ)) hReal
  intro S_j κ qZ test hZ
  have heq : (exec (UC.composeMulti ρ F.toProtocol) S_j
      test.corrupted test.env κ test.aux).eval =
      (exec (UC.compose ρ.toJoint (F.multiSessionProtocol (Fin m))) (hybridSim S_D)
        test.corrupted test.env κ test.aux).eval :=
    (exec_compose_toJoint_multiSessionProtocol ρ F (hybridSim S_D) test.corrupted test.env
      κ test.aux).symm
  simpa only [ucDummyGame, ucGame, heq] using hComp κ qZ test hZ

/-- **Factor-`1` concrete JUC composition (arbitrary adversary, `multiSessionProtocol`):** in the
statistical, call-bounded, fixed-`n`-party, fixed-`m`-session, static-corruption, pull-only UC
model (#6043, #11047; step toward Theorem 1 of [CanettiRabin2003]), for any adversary `A` of
concrete call budget `qA : ℕ → ℕ` and any dummy simulator budget `qD : ℕ → ℕ`, composing the JUC
dummy simulator with `compSim _ A` yields simulator budget `ucCompSimBound (qD κ + 1) (qA κ)`
and factor-`1` error `ε_joint κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))`. -/
theorem compose_toJoint_indistinguishableWithin
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {ρHat : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR}
    {S_D : Adversary n
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (RoutedNetR SubOut BackR)}
    {qρ qD qA : ℕ → ℕ} {ε_joint : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin
      (ucDummyGame ρHat) (ucGame (F.multiSessionProtocol (Fin m)) S_D) ucWithinCalls ε_joint)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ)
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S_out := compSim (jointDemux (hybridSim S_D)) A
    (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (UC.compose ρ.toJoint ρHat) A)
        (ucGame (UC.composeMulti ρ F.toProtocol) S_out)
        ucWithinCalls
        (fun κ qZ => ε_joint κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) :=
  compSim_indistinguishableWithin
    (fun κ => jointDemux_hybridSim_isBounded_at (hSD κ))
    (compose_toJoint_dummy_indistinguishableWithin hρ hReal) A hA

/-! ### Compatibility bridges with `JointState.lean` -/

/-- Lifting a concrete factor-`1` JUC dummy-adversary realization with polynomial budgets `pρ`, `pD`
back to `JointState.lean`'s `EmulatesWithin (compose ρ.toJoint ρHat) (composeMulti ρ F.toProtocol)`.
-/
theorem compose_toJoint_to_emulatesWithin
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {ρHat : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR}
    {S_D : Adversary n
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (RoutedNetR SubOut BackR)}
    {pρ pD : Polynomial ℕ} {ε_joint : ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hSD : S_D.PolyBounded pD)
    (hReal : Game.IndistinguishableWithin
      (ucDummyGame ρHat) (ucGame (F.multiSessionProtocol (Fin m)) S_D) ucWithinCalls ε_joint) :
    EmulatesWithin (UC.compose ρ.toJoint ρHat) (UC.composeMulti ρ F.toProtocol)
      (compSimPoly (pD + 1))
      (fun pA pZ κ => ε_joint κ ((absorbPoly (absorbPoly pZ pA) pρ).eval κ)) := by
  have hSj : (jointDemux (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (hybridSim S_D)).PolyBounded (pD + 1) := fun κ C => by
    simpa only [Polynomial.eval_add, Polynomial.eval_one] using
      jointDemux_hybridSim_isBounded_at (fun C => hSD κ C) C
  simpa only [eval_absorbPoly, ucAbsorbBound] using
    (emulatesDummyWithin_of_game hSj
      (compose_toJoint_dummy_indistinguishableWithin (fun κ C => hρ κ C) hReal)).emulatesWithin

/-- Concrete factor-`1` JUC realization with polynomial budgets and negligible loss along polynomial
schedules implies asymptotic `Emulates (compose ρ.toJoint ρHat) (composeMulti ρ F.toProtocol)`. -/
theorem compose_toJoint_to_emulates
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {ρHat : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR}
    {S_D : Adversary n
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (RoutedNetR SubOut BackR)}
    {pρ pD : Polynomial ℕ} {ε_joint : ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hSD : S_D.PolyBounded pD)
    (hReal : Game.IndistinguishableWithin
      (ucDummyGame ρHat) (ucGame (F.multiSessionProtocol (Fin m)) S_D) ucWithinCalls ε_joint)
    (hNeg : ∀ pZ : Polynomial ℕ, Negligible (fun κ => ε_joint κ (pZ.eval κ))) :
    Emulates (UC.compose ρ.toJoint ρHat) (UC.composeMulti ρ F.toProtocol) :=
  (compose_toJoint_to_emulatesWithin hρ hSD hReal).emulates fun pA pZ =>
    hNeg (absorbPoly (absorbPoly pZ pA) pρ)

end Cslib.Crypto.Protocols.UC
