/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleSearch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.OuterSearchParameters
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.LinearSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Tactic.Space

/-!
# Increasing time guesses on the original input

The outer caller stores the input length, a binary time guess and an optional final decision.
Each guess runs the complete schedule search with the block width and horizon that its
`Parameters` select. An undecided search increments the guess; either Boolean decision stops.
Only the final Boolean is emitted. No time bound or time-constructibility witness is consulted
by the machine.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.OuterSearch

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

variable (E : ScheduleSearch.Evaluator)

/-- Original input length, current time guess and a returned decision. -/
structure CallerState where
  /-- Original input length. -/
  inputLength : ℕ
  /-- Current time guess. -/
  guess : ℕ
  /-- Optional final Boolean decision once found. -/
  result : Option Bool
  deriving @[expose] DecidableEq

/-- Right-nested binary encoding of `inputLength`, `guess`, and `result` (silent-option tag). -/
enc_structure encCaller : CallerState where
  inputLength : encNat, guess : encNat, result : (encSilentOption encBool)

/-- One outer caller or one suspended caller with its schedule-search state. -/
abbrev State := CallerState ⊕ (CallerState × ScheduleSearch.State E)

/-- Begin with a positive guess at least the input length. -/
@[expose] def initial (N : ℕ) : State E := .inl ⟨N, N + 1, none⟩

/-- Actual runtime arguments for the current guess. -/
@[expose] def parameters (P : Parameters) (state : CallerState) : ScheduleSearch.Args :=
  ⟨state.inputLength, P.blockWidth state.guess, P.horizon state.guess⟩

/-- Both accepting and rejecting returned decisions stop the caller. -/
@[expose] def pending (state : CallerState) : Bool := !state.result.isSome

/-- Start exactly one native schedule search on the original input. -/
@[expose] def request (P : Parameters) : CallerState → Option (ScheduleSearch.State E) :=
  fun state => if pending state then some (ScheduleSearch.initial E (parameters P state)) else none

/-- A live result advances the guess; a decision, including false, is retained. -/
@[expose] def resume (state : CallerState) (returned : ScheduleSearch.State E) : CallerState :=
  match ScheduleSearch.answer returned with
  | none => ⟨state.inputLength, state.guess + 1, none⟩
  | some result => ⟨state.inputLength, state.guess, some result⟩

/-- The fixed caller template is halted; actual lengths enter through `initial`. -/
@[expose] def caller : QueryMachine CallerState where
  init := ⟨0, 0, some false⟩
  query _ := 0
  next := Prod.fst
  emit _ := []
  halted := fun state => !pending state
  finish := fun state => state.result.toList

/-- The fixed machine does not capture any runtime time bound. -/
@[expose] def machine (k : ℕ) (P : Parameters) : QueryMachine (State E) :=
  caller.withCalls (ScheduleSearch.machine E k) (request E P) (resume E)

variable {E} in
/-- Returned decision, absent while a schedule search is suspended. -/
@[expose] def answer : State E → Option Bool :=
  Sum.elim CallerState.result (fun _ => none)

/-- The caller and the single active search are charged separately. -/
@[expose] noncomputable def encState : State E ↪ List Bool :=
  encSum encCaller (encProd encCaller (ScheduleSearch.encState E))

/-- Native positive starting guess from the measured input length. -/
theorem initial_inSpace : ComputableInSpaceWithOutput (initial E) encNat (encState E)
    (fun N => (encNat N).length) := by
  space [initial, encState]

attribute [local fun_prop] ScheduleSearch.encArgs_mk_budget in
/-- Native block arguments are computed from the actual binary guess. -/
theorem parameters_inSpace (P : Parameters) : ComputableInSpaceWithOutput (parameters P) encCaller
    ScheduleSearch.encArgs (fun a => (encCaller a).length) := by
  have := P.blockWidth_inSpace
  have := P.horizon_inSpace
  space [parameters]

/-- Native stopping guard depends only on the returned Boolean option. -/
theorem pending_inSpace : ComputableInSpaceWithOutput pending encCaller encBool
    (fun a => (encCaller a).length) := by
  space [pending]

/-- One schedule-search request stores its actual runtime arguments. -/
theorem request_inSpace (P : Parameters) : ComputableInSpaceWithOutput (request E P) encCaller
    (encSilentOption (ScheduleSearch.encState E)) (fun a => (encCaller a).length) := by
  have := pending_inSpace
  have := budget_comp_linear (ScheduleSearch.initial_inSpace E) (parameters_inSpace P)
  space [request]

/-- Native return handling charges the saved caller and the actual returned search state. -/
theorem resume_inSpace : ComputableInSpaceWithOutput
    (fun a : CallerState × ScheduleSearch.State E => resume E a.1 a.2)
    (encProd encCaller (ScheduleSearch.encState E)) encCaller
    (fun a => (encProd encCaller (ScheduleSearch.encState E) a).length) := by
  have := ScheduleSearch.answer_inSpace E
  space [resume]

/-- Native linear-space certificates for all five components of `machine`, covering entry,
schedule-search execution, return and final Boolean output. -/
theorem machine_linearSpace (k : ℕ) (P : Parameters) :
    (machine E k P).LinearSpace (encState E) := by
  have hcaller : caller.LinearSpace encCaller :=
    { query := budget_const 0
      next := fst _ _
      emit := budget_const []
      halted := budget_finite Bool.not pending_inSpace
      finish := (budget_comp_linear (g := Option.toList (α := Bool))
        (of_inO ComputableInDegree.optionBoolToList.inO_one)
        (encCaller_result_budget (budget_id (.refl _)))).of_enc_eq fun _ => rfl }
  exact hcaller.withCalls (ScheduleSearch.machine_query_inSpace E k)
    (ScheduleSearch.machine_next_inSpace E k) (ScheduleSearch.machine_halted_inSpace E k)
    (request_inSpace E P) (resume_inSpace E)

end Turing.MultiTapePTM.BlockComputation.OuterSearch
