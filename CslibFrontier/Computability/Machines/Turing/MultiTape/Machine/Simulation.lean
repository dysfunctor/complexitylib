/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Program

/-!
# Program-level simulation of instructions

One-instruction simulation and commuting control-state relabelling preserve the entire clocked
`OracleComp` program before any interpretation of choices or oracle effects. Source and target
may use different alphabets, tapes, channels and choices over the same typed effect interface.

Distributional bounded-block simulation (`run_interpret_runConfigFrom_mul_indexed` and
`run_interpret_runConfigFrom_mul`) lives in `MultiTape.Machine.Halting`.

## Main results

* `Turing.MultiTapeMachine.runConfigFrom_map`: one-instruction simulation preserves the entire
  typed program, before interpretation.
* `Turing.MultiTapeMachine.runConfigFrom_mapState`: commuting transition tables preserve clocked
  execution under a possibly noninjective control-state relabelling.

## References

Adapted from MultiTape/Oracle/Simulation.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8` to the common machine and typed program interface.
-/

public section

namespace Turing.MultiTapeMachine

open Cslib

universe u v w

variable {k k' : ℕ} {Symbol Symbol' State State' Oracle Oracle' : Type}
  {Query : Type u} {spec : OracleSpec.{u, 0} Query}
  {Choose : Type → Type v} {Choose' : Type → Type w}
  {input : List Symbol} {input' : List Symbol'} [DecidableEq Oracle] [DecidableEq Oracle']
  (source : MultiTapeMachine k Symbol State Oracle Choose)
  (target : MultiTapeMachine k' Symbol' State' Oracle' Choose')
  (choose : Choose (Action k Symbol State Oracle) → OracleComp spec (Action k Symbol State Oracle))
  (choose' : Choose' (Action k' Symbol' State' Oracle') →
    OracleComp spec (Action k' Symbol' State' Oracle'))
  (query : Oracle → List Symbol → OracleComp spec (List Symbol))
  (query' : Oracle' → List Symbol' → OracleComp spec (List Symbol'))

/-- A one-instruction program simulation preserves every clocked run. The hypothesis includes
halted configurations, and the embedding may change the tape alphabet and input word. -/
theorem runConfigFrom_map
    (embed : Config k Symbol State Oracle input → Config k' Symbol' State' Oracle' input')
    (hstep : ∀ cfg, target.runConfigFrom choose' query' 1 (embed cfg) =
      embed <$> source.runConfigFrom choose query 1 cfg)
    (fuel : ℕ) (cfg : Config k Symbol State Oracle input) :
    target.runConfigFrom choose' query' fuel (embed cfg) =
      embed <$> source.runConfigFrom choose query fuel cfg := by
  induction fuel generalizing cfg with
  | zero => simp
  | succ fuel ih =>
    rw [show fuel + 1 = 1 + fuel by lia, target.runConfigFrom_add, source.runConfigFrom_add,
      hstep, bind_map_left, map_bind]
    congr 1 with next : 1
    exact ih next

/-- Relabelling control preserves the full clocked program when transition tables commute.
The map need not be injective: the table equation must hold at every source state, including
states identified by the map. Halting is preserved, and the fuel and query handler are unchanged. -/
theorem runConfigFrom_mapState [Functor Choose]
    (source : MultiTapeMachine k Symbol State Oracle Choose)
    (target : MultiTapeMachine k Symbol State' Oracle Choose)
    (choose : {α : Type} → Choose α → OracleComp spec α)
    (hchoose : ∀ {α β : Type} (f : α → β) (choices : Choose α),
      choose (f <$> choices) = f <$> choose choices)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (f : State → State')
    (htr : ∀ state inp work answer,
      target.tr (f state) inp work answer = Action.mapState f <$> source.tr state inp work answer)
    (fuel : ℕ) (cfg : Config k Symbol State Oracle input) :
    target.runConfigFrom choose query fuel (Config.mapState f cfg) =
      Config.mapState f <$> source.runConfigFrom choose query fuel cfg := by
  apply runConfigFrom_map source target choose choose query query (Config.mapState f) ?_ fuel cfg
  intro cfg
  cases hs : cfg.tapes.state with
  | none => simp [runConfigFrom, Config.mapState, Cfg.mapState, hs]
  | some state =>
    simp only [runConfigFrom, Config.mapState, Cfg.mapState, hs, Option.map_some,
      Cfg.inputSymbol, htr, hchoose, bind_map_left, map_bind]
    congr 1 with action : 1
    cases action <;> simp [Action.mapState, Config.mapState, Config.step, Config.receive,
      Turing.Action.apply, Cfg.mapState]

end Turing.MultiTapeMachine
