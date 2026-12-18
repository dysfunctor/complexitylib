/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle


/-!
# Indifferentiability Framework

This module defines the indifferentiability framework between a real construction `(C^P, P)` built
from an ideal primitive `P` and an ideal functionality with a stateful simulator `(F, S^F)` (after
[MaurerRennerHolenstein2004]; single-stage composition is tracked separately in `#3673`).

## Scope

* **Information-theoretic / query-bounded model:** Distinguishers `D` and simulators `S` are
  arbitrary probabilistic oracle programs; security guarantees are purely information-theoretic
  against query budgets (`IndiffDistinguisher.CostBounded`, `IndiffSimulator.QueryBounded`) with no
  computational runtime bounds on `D` or `S`.
* **`IndiffSimulator.QueryBounded`:** `S.QueryBounded qS` bounds the number of ideal-functionality
  `F`-queries made **per `P`-call** `S.sim p s` (ignoring private coins).
* **Citation status (unregistered framework step):** `[MaurerRennerHolenstein2004]` is cited as
  background from Crossref/OpenAlex bibliographic metadata only; the primary PDF was not
  inspected locally, so no internal theorem, section, or page locators or `CslibFrontierResults/`
  registrations are claimed here (tracking issue `#5293`).

## Main definitions

* `Cslib.Crypto.IndiffSpec`: the disjoint sum `(fun _ : HQuery => HDigest) ⊕ₒ
  (fun _ : PQuery => PResp)` of the public hash interface and the underlying primitive interface.
* `Cslib.Crypto.IndiffOracle`: a stateful probabilistic oracle with an initial state distribution,
  covering both eagerly sampled finite primitives (`indiffEagerUniformFunc`) and lazy
  infinite-domain random oracles (`indiffLazyUniformRO`).
* `Cslib.Crypto.IndiffConstruction`, `Cslib.Crypto.IndiffSimulator`,
  `Cslib.Crypto.IndiffDistinguisher`: constructions, stateful simulators querying `F`, and adaptive
  distinguishers with private randomness.
* `Cslib.Crypto.indiffRealGame`, `Cslib.Crypto.indiffIdealGame`, `Cslib.Crypto.indiffAdvantage`
  (and unfolding lemma `Cslib.Crypto.indiffAdvantage_eq`): real and ideal execution games and
  the indifferentiability distinguishing advantage.

## Main results

* `Cslib.Crypto.indiffRealGame_eagerOracle`: simplifies `indiffRealGame` against an eager
  ideal oracle to sampling `impl ← μ` and running `indiffRealFixed`.

## References

* [U. Maurer, R. Renner, and C. Holenstein, *Indifferentiability, Impossibility Results on
  Reductions, and Applications to the Random Oracle
  Methodology*][MaurerRennerHolenstein2004].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability
open scoped ENNReal

/-! ### Indifferentiability interfaces, oracles, constructions, and simulators -/

/-- The combined oracle specification exposed to an indifferentiability distinguisher: left
queries (`HQuery → HDigest`) address the hash interface (`C^P` or `F`), while right queries
(`PQuery → PResp`) address the primitive interface (`P` or `S^F`). -/
abbrev IndiffSpec (HQuery HDigest PQuery PResp : Type) : OracleSpec (HQuery ⊕ PQuery) :=
  (fun _ : HQuery => HDigest) ⊕ₒ (fun _ : PQuery => PResp)

/-- A stateful probabilistic oracle with an initial state distribution, covering both eagerly
sampled finite ideal primitives and lazily sampled random oracles on infinite domains. -/
structure IndiffOracle (Query Resp : Type) where
  /-- Internal state carrier. -/
  State : Type
  /-- Distribution of the initial state. -/
  init : PMF State
  /-- Stateful query handler. -/
  answer : Query → StateT State PMF Resp

/-- An oracle construction `C` answering each hash query in `HQuery` via queries to a primitive
`PQuery → PResp`. -/
abbrev IndiffConstruction (HQuery HDigest PQuery PResp : Type) :=
  HQuery → OracleComp (fun _ : PQuery => PResp) HDigest

/-- A stateful probabilistic simulator `S` answering primitive queries in `PQuery` with oracle
access to the ideal functionality `F : HQuery → HDigest`. -/
structure IndiffSimulator (HQuery HDigest PQuery PResp : Type) where
  /-- Internal simulator state. -/
  State : Type
  /-- Initial simulator state. -/
  init : State
  /-- Stateful simulator handler with private coins and oracle access to `F`. -/
  sim : PQuery → StateT State (ProbOracleComp (fun _ : HQuery => HDigest)) PResp

/-- An adaptive indifferentiability distinguisher with private randomness querying `IndiffSpec`. -/
abbrev IndiffDistinguisher (HQuery HDigest PQuery PResp : Type) :=
  ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp) Bool

/-- Query the left (hash / ideal functionality) interface of `IndiffSpec`. -/
@[expose] def indiffQueryH {HQuery HDigest PQuery PResp : Type} (x : HQuery) :
    ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp) HDigest :=
  ProbOracleComp.query (spec := IndiffSpec HQuery HDigest PQuery PResp) (Sum.inl x)

/-- Query the right (primitive / simulator) interface of `IndiffSpec`. -/
@[expose] def indiffQueryP {HQuery HDigest PQuery PResp : Type} (p : PQuery) :
    ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp) PResp :=
  ProbOracleComp.query (spec := IndiffSpec HQuery HDigest PQuery PResp) (Sum.inr p)

/-- Per-call query budget predicate for a simulator: every call `S.sim p s` makes at most `qS`
queries to the ideal functionality `F` (ignoring private coin draws). -/
@[expose] def IndiffSimulator.QueryBounded {HQuery HDigest PQuery PResp : Type}
    (S : IndiffSimulator HQuery HDigest PQuery PResp) (qS : ℕ) : Prop :=
  ∀ p s, ProbOracleComp.IsQueryBounded (S.sim p s) qS

/-- Query budget predicate on a distinguisher's external calls (`HQuery ⊕ PQuery`), assigning zero
cost to private uniform draws. -/
@[expose] def IndiffDistinguisher.CostBounded {HQuery HDigest PQuery PResp : Type}
    (cost : HQuery ⊕ PQuery → ℕ)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) (Q : ℕ) : Prop :=
  IsCostBounded (Sum.elim (fun _ => 0) cost) D Q

/-! ### Standard ideal oracles -/

/-- Eagerly sampled ideal primitive drawn from `μ` and answered deterministically by `eval`. -/
@[expose] noncomputable def indiffEagerOracle {Impl Query Resp : Type}
    (μ : PMF Impl) (eval : Impl → Query → Resp) : IndiffOracle Query Resp where
  State := Impl
  init := μ
  answer q impl := PMF.pure (eval impl q, impl)

/-- Eagerly sampled uniformly random function `f : Query → Resp`. -/
@[expose] noncomputable def indiffEagerUniformFunc (Query Resp : Type)
    [Fintype Query] [DecidableEq Query] [Fintype Resp] [Nonempty Resp] :
    IndiffOracle Query Resp :=
  indiffEagerOracle (PMF.uniformOfFintype (Query → Resp)) (fun f q => f q)

/-- Lazily sampled uniformly random oracle `F : Query → Resp` (valid on infinite `Query`). -/
@[expose] noncomputable def indiffLazyUniformRO (Query Resp : Type)
    [DecidableEq Query] [Fintype Resp] [Nonempty Resp] : IndiffOracle Query Resp where
  State := RandomOracle.Cache (fun _ : Query => Resp)
  init := PMF.pure (fun _ => none)
  answer := RandomOracle.answer (fun _ => PMF.uniformOfFintype Resp)

/-! ### Real and ideal indifferentiability games -/

/-- Stateful handler for the real world `(C^P, P)` on state `P.State`. -/
@[expose] noncomputable def indiffRealHandler {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp) :
    (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT P.State PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q) :=
  sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
    (sumHandler (fun x => interpret P.answer (C x)) P.answer)

/-- Real indifferentiability game: run distinguisher `D` against `(C^P, P)`. -/
@[expose] noncomputable def indiffRealGame {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) : PMF Bool :=
  P.init.bind fun s₀ => ((interpret (indiffRealHandler C P) D).run s₀).map Prod.fst

/-- Run `D` against a fixed deterministic primitive `eval` in the real world. -/
@[expose] noncomputable def indiffRealFixed {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (eval : PQuery → PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) : PMF Bool :=
  interpret (sumHandler ProbComp.unifOracle
    (sumHandler (fun x => interpret (fun p => PMF.pure (eval p)) (C x))
      (fun p => PMF.pure (eval p)))) D

/-- On an eager ideal primitive `indiffEagerOracle μ eval`, `indiffRealGame` samples `impl ← μ`
and runs `D` (with its private uniform coins) against the deterministic primitive `eval impl`. -/
theorem indiffRealGame_eagerOracle {Impl HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (μ : PMF Impl) (eval : Impl → PQuery → PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) :
    indiffRealGame C (indiffEagerOracle μ eval) D =
      μ.bind (fun impl => indiffRealFixed C (eval impl) D) := by
  unfold indiffRealGame indiffRealFixed
  dsimp only [indiffEagerOracle]
  congr 1
  funext impl
  let h : (q : ℕ ⊕ (HQuery ⊕ PQuery)) → Impl →
      PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q) :=
    fun q s => sumHandler ProbComp.unifOracle
      (sumHandler (fun x => interpret (fun p => PMF.pure (eval s p)) (C x))
        (fun p => PMF.pure (eval s p))) q
  have hro : indiffRealHandler C (indiffEagerOracle μ eval) =
      fun q (s : Impl) => (fun a => (a, s)) <$> h q s := by
    funext q s
    rcases q with n | (x | p)
    · simp only [indiffRealHandler, h, StateT.lift, bind_pure_comp]
      rfl
    · have h1 := run_interpret_readOnly (fun p (s : Impl) => PMF.pure (eval s p)) (C x) s
      have h2 : (fun (p : PQuery) (s : Impl) => (fun a => (a, s)) <$> PMF.pure (eval s p)) =
          (fun p (s : Impl) => PMF.pure (eval s p, s)) := by
        funext p s
        exact PMF.pure_map _ _
      rw [h2] at h1
      exact h1
    · exact (PMF.pure_map (fun a => (a, s)) (eval s p)).symm
  have hrun := run_interpret_readOnly h D impl
  have hstep : (interpret (indiffRealHandler C (indiffEagerOracle μ eval)) D).run impl =
      (fun a => (a, impl)) <$> interpret (fun q => h q impl) D :=
    (congrArg (fun f => (interpret (m := StateT Impl PMF) f D).run impl) hro).trans hrun
  change ((interpret (indiffRealHandler C (indiffEagerOracle μ eval)) D).run impl).map Prod.fst = _
  rw [hstep]
  change ((interpret (fun q => h q impl) D).map (·, impl)).map Prod.fst = _
  rw [PMF.map_comp]
  exact PMF.map_id _

/-- Stateful handler for the ideal world `(F, S^F)` on joint state `F.State × S.State`. -/
@[expose] noncomputable def indiffIdealHandler {HQuery HDigest PQuery PResp : Type}
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp) :
    (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT (F.State × S.State) PMF
        (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q) :=
  sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
    (sumHandler
      (fun x st => (F.answer x st.1).map fun (y, f') => (y, (f', st.2)))
      (fun p st =>
        ((interpret (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) F.answer)
          (S.sim p st.2)).run st.1).map fun ((r, s'), f') => (r, (f', s'))))

/-- Ideal indifferentiability game: run distinguisher `D` against `(F, S^F)`. -/
@[expose] noncomputable def indiffIdealGame {HQuery HDigest PQuery PResp : Type}
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) : PMF Bool :=
  F.init.bind fun f₀ =>
    ((interpret (indiffIdealHandler F S) D).run (f₀, S.init)).map Prod.fst

/-- Indifferentiability distinguishing advantage `|Pr[Real = true] - Pr[Ideal = true]|`,
defined as the real coercion of `Cslib.Crypto.Game.advantage`. -/
@[expose] noncomputable def indiffAdvantage {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) : ℝ :=
  (Game.advantage (indiffRealGame C P D) (indiffIdealGame F S D) : ℝ)

/-- Expand `indiffAdvantage` as `|Pr[Real = true] - Pr[Ideal = true]|`. -/
theorem indiffAdvantage_eq {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) :
    indiffAdvantage C P F S D =
      |(indiffRealGame C P D true).toReal - (indiffIdealGame F S D true).toReal| := by
  rw [indiffAdvantage, Game.coe_advantage]
  rfl

end Cslib.Crypto
