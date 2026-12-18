/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Program
public import CslibFrontier.Languages.Probabilistic.QueriesWith.Basic

/-!
# Deterministic multi-tape oracle machines

Embeds an upstream deterministic `MultiTapeTM` into the shared `MultiTapeMachine ... Id` model
with unused oracle channels (`Turing.MultiTapeMachine.ofDeterministic`), and establishes the basic
clock bounds on query count, query length, and output length for deterministic runs of any
`MultiTapeMachine` (`Turing.MultiTapeMachine.length_queriesWith_runConfigFrom_le`,
`Turing.MultiTapeMachine.length_le_of_mem_queriesWith_runConfigFrom`,
`Turing.MultiTapeMachine.length_output_interpret_runConfigFrom_le`).

This module is free of `PMF` and probabilistic machines, mirroring
`MultiTape.Probabilistic.Deterministic` and `MultiTape.Counting.Deterministic`.

## Main definitions

* `Turing.MultiTapeMachine.ofDeterministic`: embed an upstream deterministic machine with unused
  oracle channels.

## Main results

* `Turing.MultiTapeMachine.runConfigFrom_ofDeterministic`,
  `Turing.MultiTapeMachine.run_ofDeterministic`: running the embedding agrees with the upstream
  clocked run and makes no oracle calls.
* `Turing.MultiTapeMachine.length_queriesWith_runConfigFrom_le`: a deterministic run makes at most
  one request per instruction.
* `Turing.MultiTapeMachine.length_le_of_mem_queriesWith_runConfigFrom`: its requests grow by at
  most one symbol per instruction beyond what the query buffers already hold.
* `Turing.MultiTapeMachine.length_output_interpret_runConfigFrom_le`: a deterministic oracle run
  writes at most one output symbol per instruction.
-/

@[expose] public section

namespace Turing.MultiTapeMachine

open Cslib

variable {k : ℕ} {Symbol State Oracle : Type} {input : List Symbol}

/-- Embed a deterministic upstream machine as a deterministic oracle machine with unused channels,
retaining its states and ordinary tapes. -/
noncomputable def ofDeterministic (machine : MultiTapeTM k Symbol State) :
    MultiTapeMachine k Symbol State Oracle Id where
  initial := machine.q₀
  tr state symbol work _ :=
    .step (machine.tr state symbol work) (fun _ => none) (fun _ => 0)

/-- Embedding a deterministic machine preserves its initial control state. -/
@[simp, scoped grind =]
theorem ofDeterministic_initial (machine : MultiTapeTM k Symbol State) :
    (ofDeterministic (Oracle := Oracle) machine).initial = machine.q₀ := rfl

/-- Embedding a deterministic machine runs its transition with blank oracle writes and zero head
moves. -/
@[scoped grind =]
theorem ofDeterministic_tr (machine : MultiTapeTM k Symbol State)
    (state : State) (symbol : Option Symbol) (work : Fin k → Option Symbol)
    (answer : Oracle → Option Symbol) :
    (ofDeterministic (Oracle := Oracle) machine).tr state symbol work answer =
      .step (machine.tr state symbol work) (fun _ => none) (fun _ => 0) := rfl

/-- Running a deterministic embedding with unused channels makes no oracle calls and agrees with
the upstream clocked run. -/
theorem runConfigFrom_ofDeterministic [DecidableEq Oracle] {Query : Type}
    {spec : OracleSpec.{0, 0} Query} (machine : MultiTapeTM k Symbol State)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (fuel : ℕ) (cfg : Config k Symbol State Oracle input) :
    (ofDeterministic (Oracle := Oracle) machine).runConfigFrom pure query fuel cfg =
      pure { cfg with tapes := machine.runFrom cfg.tapes fuel } := by
  induction fuel generalizing cfg with
  | zero => rfl
  | succ fuel ih =>
    cases hs : cfg.tapes.state with
    | none =>
      have hh : machine.runFrom cfg.tapes (fuel + 1) = cfg.tapes :=
        Function.iterate_fixed (MultiTapeTM.step_of_halt hs) _
      simp [runConfigFrom, hs, hh]
    | some state =>
      simp only [runConfigFrom, hs, ofDeterministic_tr, pure_bind]
      rw [ih]
      congr 1
      simp only [MultiTapeTM.runFrom, Function.iterate_succ_apply]
      rw [MultiTapeTM.step_of_state hs]
      simp [Config.step]

/-- The output program of a deterministic embedding is the pure upstream output. -/
theorem run_ofDeterministic [DecidableEq Oracle] {Query : Type}
    {spec : OracleSpec.{0, 0} Query} (machine : MultiTapeTM k Symbol State)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (fuel : ℕ) (input : List Symbol) :
    (ofDeterministic (Oracle := Oracle) machine).run pure query fuel input =
      pure (machine.runFrom (machine.initCfg input) fuel).output := by
  simp only [run, runFrom, runConfigFrom_ofDeterministic, initialConfig, ofDeterministic_initial,
    map_pure]
  rfl

/-- **A deterministic run makes at most one request per instruction**, under every answer
function. -/
theorem length_queriesWith_runConfigFrom_le {Choose : Type → Type} [DecidableEq Oracle]
    (machine : MultiTapeMachine k Symbol State Oracle Choose)
    (pick : Choose (Action k Symbol State Oracle) → Action k Symbol State Oracle)
    (answer : Oracle × List Symbol → List Symbol) (fuel : ℕ)
    (cfg : Config k Symbol State Oracle input) :
    (OracleComp.queriesWith answer (machine.runConfigFrom (fun choices => pure (pick choices))
      (fun oracle word => OracleComp.query (oracle, word)) fuel cfg)).length ≤ fuel := by
  induction fuel generalizing cfg with
  | zero => simp
  | succ fuel ih =>
    cases hs : cfg.tapes.state with
    | none => simp [runConfigFrom, hs]
    | some state =>
      simp only [runConfigFrom, hs, pure_bind]
      cases pick (machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols) with
      | step action symbol move => exact (ih _).trans (Nat.le_succ _)
      | query oracle next =>
        rw [OracleComp.queriesWith_query_bind, List.length_cons]
        exact Nat.succ_le_succ (ih _)

/-- **A deterministic run makes short requests.** If every query buffer of a configuration holds at
most `bound` symbols, then every request of `fuel` instructions has at most `bound + fuel` symbols,
under every answer function. -/
theorem length_le_of_mem_queriesWith_runConfigFrom {Choose : Type → Type} [DecidableEq Oracle]
    (machine : MultiTapeMachine k Symbol State Oracle Choose)
    (pick : Choose (Action k Symbol State Oracle) → Action k Symbol State Oracle)
    (answer : Oracle × List Symbol → List Symbol) (fuel : ℕ)
    (cfg : Config k Symbol State Oracle input) (bound : ℕ)
    (hbuffers : ∀ oracle, (cfg.channels oracle).queryBuffer.length ≤ bound)
    (q : Oracle × List Symbol)
    (hq : q ∈ OracleComp.queriesWith answer (machine.runConfigFrom
      (fun choices => pure (pick choices)) (fun oracle word => OracleComp.query (oracle, word))
      fuel cfg)) :
    q.2.length ≤ bound + fuel := by
  induction fuel generalizing cfg bound with
  | zero => simp at hq
  | succ fuel ih =>
    cases hs : cfg.tapes.state with
    | none => simp [runConfigFrom, hs] at hq
    | some state =>
      simp only [runConfigFrom, hs, pure_bind] at hq
      cases ha : pick (machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols) with
      | step action symbol move =>
        rw [ha] at hq
        refine (ih _ (bound + 1) (fun oracle => ?_) hq).trans (by omega)
        simpa only [Config.step, List.length_append] using
          Nat.add_le_add (hbuffers oracle) (symbol oracle).length_toList_le
      | query oracle next =>
        rw [ha] at hq
        simp only [OracleComp.queriesWith_query_bind, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact (hbuffers oracle).trans (Nat.le_add_right ..)
        refine (ih _ bound (fun other => ?_) hq).trans (by omega)
        by_cases h : other = oracle <;> simp [Config.receive, h, hbuffers]

/-- **A deterministic oracle run writes at most one output symbol per instruction**, regardless of
how long the oracle replies are. -/
theorem length_output_interpret_runConfigFrom_le {Choose : Type → Type} [DecidableEq Oracle]
    (machine : MultiTapeMachine k Symbol State Oracle Choose)
    (pick : Choose (Action k Symbol State Oracle) → Action k Symbol State Oracle)
    (answer : Oracle × List Symbol → List Symbol) (fuel : ℕ)
    (cfg : Config k Symbol State Oracle input) :
    (OracleComp.interpret (m := Id) answer (machine.runConfigFrom
      (fun choices => pure (pick choices)) (fun oracle word => OracleComp.query (oracle, word))
      fuel cfg)).tapes.output.length ≤ cfg.tapes.output.length + fuel := by
  induction fuel generalizing cfg with
  | zero => exact le_rfl
  | succ fuel ih =>
    cases hs : cfg.tapes.state with
    | none =>
      simp only [runConfigFrom, hs, OracleComp.interpret_pure]
      exact Nat.le_add_right ..
    | some state =>
      simp only [runConfigFrom, hs, pure_bind]
      cases pick (machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols) with
      | step action symbol move =>
        refine (ih _).trans ?_
        have hstep : (cfg.step action symbol move).tapes.output.length ≤
            cfg.tapes.output.length + 1 := by
          cases ho : action.output <;> simp [Config.step, Turing.Action.apply, ho]
        omega
      | query oracle next =>
        simp only [OracleComp.interpret_id_query_bind]
        refine (ih _).trans ?_
        simp only [Config.receive]
        omega

end Turing.MultiTapeMachine
