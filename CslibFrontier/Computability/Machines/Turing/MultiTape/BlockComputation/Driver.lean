/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.InputLength
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.OuterSearch

/-!
# Fixed block-simulation driver

A fixed machine first scans its original read-only input, then starts the increasing-guess
outer search with the measured length. Neither a supplied input length nor a time bound enters
its initial state. Intermediate stages are silent; the final output is one Boolean. The driver
is generic over the schedule evaluator and the guess parameters; Williams's square-root-space
simulation is one instance.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.Driver

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

variable (E : ScheduleSearch.Evaluator)

/-- Input-length scanner or the active increasing-guess search. -/
abbrev State := QueryMachine.InputLength.State ⊕ OuterSearch.State E

/-- The measured counter enters the outer search without copying the input. -/
@[expose] def resume (state : QueryMachine.InputLength.State) : OuterSearch.State E :=
  OuterSearch.initial E state.index

/-- Scan first, then simulate the source on the same original input. -/
@[expose] def machine (k : ℕ) (P : OuterSearch.Parameters) : QueryMachine (State E) where
  init := .inl QueryMachine.InputLength.machine.init
  query := Sum.elim QueryMachine.InputLength.machine.query (OuterSearch.machine E k P).query
  next := fun (state, symbol) => state.elim
    (fun scan => if QueryMachine.InputLength.machine.halted scan then .inr (resume E scan)
      else .inl (QueryMachine.InputLength.machine.next (scan, symbol)))
    (fun active => .inr ((OuterSearch.machine E k P).next (active, symbol)))
  emit _ := []
  halted := Sum.elim (fun _ => false) (OuterSearch.machine E k P).halted
  finish := Sum.elim (fun _ => []) (OuterSearch.machine E k P).finish

/-- Actual scan and search payloads, including their phase tag. -/
@[expose] noncomputable def encState : State E ↪ List Bool :=
  encSum QueryMachine.InputLength.encState (OuterSearch.encState E)

/-- Native handoff computes the positive starting guess from the actual measured counter. -/
theorem resume_inSpace : ComputableInSpaceWithOutput (resume E)
    QueryMachine.InputLength.encState (OuterSearch.encState E)
    (fun a => (QueryMachine.InputLength.encState a).length) :=
  budget_comp_linear (g := OuterSearch.initial E)
    (OuterSearch.initial_inSpace E) QueryMachine.InputLength.query_inSpace

/-- Native linear-space certificates for scanning, handoff and outer search. -/
theorem machine_linearSpace (k : ℕ) (P : OuterSearch.Parameters) :
    (machine E k P).LinearSpace (encState E) :=
  have houter := OuterSearch.machine_linearSpace E k P
  .sumHandoff _ QueryMachine.InputLength.query_inSpace QueryMachine.InputLength.next_inSpace
    QueryMachine.InputLength.halted_inSpace houter.query houter.next houter.halted
    (resume_inSpace E)
    (sumElim (budget_const (encIn := QueryMachine.InputLength.encState) []) houter.finish)

end Turing.MultiTapePTM.BlockComputation.Driver
