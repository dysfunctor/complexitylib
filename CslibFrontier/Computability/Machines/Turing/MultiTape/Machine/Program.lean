/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Equivalence
public import CslibFrontier.Languages.Probabilistic.OracleComp

/-!
# Clocked machine execution as a typed program

The transition-choice and query handlers express one machine run in the shared `OracleComp`
language. A deterministic handler returns its action; a fair-coin handler samples a bit and
selects that branch. The handlers are explicit semantic parameters: an arbitrary handler need
not be fair, efficient, or even respect the choices supplied by the transition table.

Each unit of fuel executes one table instruction. Submitting a query costs one instruction;
writing its buffer and reading its reply cost ordinary instructions. The handler's internal
computation is external to this clock. Resource predicates must fix the intended choice handler
and separately account for substituted oracle implementations.

Clock exhaustion retains the entire configuration. Pausing and resuming, and replacing either
handler by another program, preserve the program itself, hence its interaction with every
stateful interpreter and the final private state. This module depends only on the PMF-free
`OracleComp` syntax; distribution-level halting and output-length bounds live in
`MultiTape.Machine.Halting`.

The interpreter and proof patterns are adapted from the cslib `crypto` branch's fair-coin
interpreter at `5ff69ca93402e7c947208dc56396d6d86203ccd8` to the common choice mechanism and
the typed program interface of cslib PR #1129.

## Main definitions

* `Turing.MultiTapeMachine.runConfigFrom`: a clocked run retaining all tapes and channels.
* `Turing.MultiTapeMachine.runFrom`, `Turing.MultiTapeMachine.run`: observe the output word.

## Main results

* `Turing.MultiTapeMachine.runConfigFrom_add`: exact pause/resume equality of programs.
* `Turing.MultiTapeMachine.interpret_runConfigFrom`: interpretation commutes with execution.
* `Turing.MultiTapeMachine.interpret_runConfigFrom_add_of_halted_list`: occurrence-preserving
  padding for `List` interpretation after halting.
* `Turing.MultiTapeMachine.runConfigFrom_toTM`: deterministic execution is the upstream run.
-/

@[expose] public section

namespace Turing.MultiTapeMachine

open Cslib

universe u u' v w

variable {k : ℕ} {Symbol State Oracle : Type w} {Query : Type u}
  {Choose : Type w → Type v} {spec : OracleSpec.{u, w} Query}
  {input : List Symbol} [DecidableEq Oracle]

/-- Unfold a bounded run, retaining the entire configuration on halting or clock exhaustion. -/
def runConfigFrom (machine : MultiTapeMachine k Symbol State Oracle Choose)
    (choose : Choose (Action k Symbol State Oracle) →
      OracleComp spec (Action k Symbol State Oracle))
    (query : Oracle → List Symbol → OracleComp spec (List Symbol)) :
    ℕ → Config k Symbol State Oracle input → OracleComp spec (Config k Symbol State Oracle input)
  | 0, cfg => pure cfg
  | fuel + 1, cfg => match cfg.tapes.state with
    | none => pure cfg
    | some state => do
      let action ← choose (machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols)
      match action with
      | .step action symbol move =>
        machine.runConfigFrom choose query fuel (cfg.step action symbol move)
      | .query oracle next =>
        let answer ← query oracle (cfg.channels oracle).queryBuffer
        machine.runConfigFrom choose query fuel (cfg.receive oracle next answer)

/-- Observe only the output word after a bounded execution. -/
def runFrom (machine : MultiTapeMachine k Symbol State Oracle Choose)
    (choose : Choose (Action k Symbol State Oracle) →
      OracleComp spec (Action k Symbol State Oracle))
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (fuel : ℕ) (cfg : Config k Symbol State Oracle input) : OracleComp spec (List Symbol) :=
  (fun final => final.tapes.output) <$> machine.runConfigFrom choose query fuel cfg

/-- Run from blank work and communication tapes. -/
def run (machine : MultiTapeMachine k Symbol State Oracle Choose)
    (choose : Choose (Action k Symbol State Oracle) →
      OracleComp spec (Action k Symbol State Oracle))
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (fuel : ℕ) (input : List Symbol) : OracleComp spec (List Symbol) :=
  machine.runFrom choose query fuel (machine.initialConfig input)

variable (machine : MultiTapeMachine k Symbol State Oracle Choose)
  (choose : Choose (Action k Symbol State Oracle) → OracleComp spec (Action k Symbol State Oracle))
  (query : Oracle → List Symbol → OracleComp spec (List Symbol))

@[simp, scoped grind =] theorem runConfigFrom_zero (cfg : Config k Symbol State Oracle input) :
    machine.runConfigFrom choose query 0 cfg = pure cfg := rfl

@[simp, scoped grind =] theorem runConfigFrom_halted (fuel : ℕ)
    (cfg : Config k Symbol State Oracle input) (h : cfg.tapes.state = none) :
    machine.runConfigFrom choose query fuel cfg = pure cfg := by
  cases fuel <;> simp [runConfigFrom, h]

@[simp, scoped grind =] theorem runFrom_zero (cfg : Config k Symbol State Oracle input) :
    machine.runFrom choose query 0 cfg = pure cfg.tapes.output := by
  simp [runFrom]

/-- Pausing and resuming preserves the entire program and uses the sum of the two clocks. -/
theorem runConfigFrom_add (first second : ℕ) (cfg : Config k Symbol State Oracle input) :
    machine.runConfigFrom choose query (first + second) cfg =
      (machine.runConfigFrom choose query first cfg >>=
        machine.runConfigFrom choose query second) := by
  induction first generalizing cfg with
  | zero => simp
  | succ first ih =>
    cases hs : cfg.tapes.state with
    | none => simp [runConfigFrom, hs]
    | some state =>
      simp only [Nat.succ_add, runConfigFrom, hs, bind_assoc]
      congr 1 with action : 1
      cases action <;> simp [ih, bind_assoc]

/-- Resume a paused execution and then observe its output. -/
theorem runFrom_add (first second : ℕ) (cfg : Config k Symbol State Oracle input) :
    machine.runFrom choose query (first + second) cfg =
      (machine.runConfigFrom choose query first cfg >>= machine.runFrom choose query second) := by
  simp only [runFrom, runConfigFrom_add, map_bind]
  rfl

/-- Substituting either handler commutes with clocked execution, before interpreting any effects.
In particular, substitution does not reset the private state shared by calls. -/
theorem interpret_runConfigFrom {Query' : Type u'} {spec' : OracleSpec.{u', w} Query'}
    (handler : (q : Query) → OracleComp spec' (spec q)) (fuel : ℕ)
    (cfg : Config k Symbol State Oracle input) :
    OracleComp.interpret handler (machine.runConfigFrom choose query fuel cfg) =
      machine.runConfigFrom (fun choices => OracleComp.interpret handler (choose choices))
        (fun oracle word => OracleComp.interpret handler (query oracle word)) fuel cfg := by
  induction fuel generalizing cfg with
  | zero => rfl
  | succ fuel ih =>
    cases hs : cfg.tapes.state with
    | none => simp [runConfigFrom, hs]
    | some state =>
      simp only [runConfigFrom, hs, OracleComp.interpret_bind]
      congr 1 with action : 1
      cases action <;> simp [ih]

/-- Substituting handlers preserves the complete output program. -/
theorem interpret_run {Query' : Type u'} {spec' : OracleSpec.{u', w} Query'}
    (handler : (q : Query) → OracleComp spec' (spec q)) (fuel : ℕ) (input : List Symbol) :
    OracleComp.interpret handler (machine.run choose query fuel input) =
      machine.run (fun choices => OracleComp.interpret handler (choose choices))
        (fun oracle word => OracleComp.interpret handler (query oracle word)) fuel input := by
  simp only [run, runFrom, OracleComp.interpret_map, interpret_runConfigFrom]

/-- Enumerating finite responses preserves every endpoint occurrence after halting.
Unlike a probability interpretation, a List interpreter may have no outcomes; this equality
does not itself assert that the machine cannot get stuck. -/
theorem interpret_runConfigFrom_add_of_halted_list
    (oracle : (q : Query) → List (spec q))
    (cfg : Config k Symbol State Oracle input) (fuel padding : ℕ)
    (hhalt : ∀ final ∈ OracleComp.interpret oracle
      (machine.runConfigFrom choose query fuel cfg), final.tapes.state = none) :
    OracleComp.interpret oracle (machine.runConfigFrom choose query (fuel + padding) cfg) =
      OracleComp.interpret oracle (machine.runConfigFrom choose query fuel cfg) := by
  rw [runConfigFrom_add, OracleComp.interpret_bind]
  change List.flatMap _ _ = _
  calc
    _ = (OracleComp.interpret oracle
        (machine.runConfigFrom choose query fuel cfg)).flatMap (fun final => [final]) := by
      apply List.flatMap_congr
      intro final hfinal
      simp [runConfigFrom_halted machine choose query _ final (hhalt final hfinal)]
    _ = _ := by simp

/-- The deterministic run program computes exactly the iterated deterministic step. -/
theorem runConfigFrom_pure {Symbol State : Type} {Query : Type u} {input : List Symbol}
    {spec : Cslib.OracleSpec.{u, 0} Query}
    (machine : MultiTapeMachine k Symbol State Empty Id) (fuel : ℕ)
    (cfg : Config k Symbol State Empty input) :
    machine.runConfigFrom (spec := spec) pure (fun oracle => oracle.elim) fuel cfg =
      pure (machine.step^[fuel] cfg) := by
  induction fuel generalizing cfg with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    cases hs : cfg.tapes.state with
    | none =>
      have hstep : machine.step cfg = cfg := by simp [step, hs]
      simp [runConfigFrom, hs, hstep, Function.iterate_fixed hstep]
    | some state =>
      simp only [runConfigFrom, hs, pure_bind, step]
      cases machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols with
      | step action symbol move => exact ih _
      | query oracle _ => exact oracle.elim

/-- Removing the empty channels from a deterministic run program gives the upstream clocked run. -/
theorem runConfigFrom_toTM {Symbol State : Type} {Query : Type u} {input : List Symbol}
    {spec : Cslib.OracleSpec.{u, 0} Query}
    (machine : MultiTapeMachine k Symbol State Empty Id) (fuel : ℕ)
    (cfg : Config k Symbol State Empty input) :
    Config.tapes <$>
        machine.runConfigFrom (spec := spec) pure (fun oracle => oracle.elim) fuel cfg =
      pure (machine.toTM.runFrom cfg.tapes fuel) := by
  rw [runConfigFrom_pure, map_pure]
  exact congrArg pure ((show Function.Semiconj Config.tapes machine.step machine.toTM.step from
    step_toTM machine).iterate_right fuel cfg)

end Turing.MultiTapeMachine
