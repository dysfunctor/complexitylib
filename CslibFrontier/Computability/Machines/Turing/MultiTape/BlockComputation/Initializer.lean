/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ConcreteEvaluator
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleSearch
public import CslibFrontier.Computability.TreeEval.Ary.Packed.ParametersSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Encoding.WidthSpace
import CslibFrontier.Tactic.Space

/-!
# Streamed native initialization of the concrete evaluator

Runtime input length, block width, schedule and horizon determine the selected packed parameters.
Each subsequent clock appends one padded zero field cell. The assignment capacity grows by one
alphabet factor during each child-coordinate clock, so no binary length expands into a bank or
power in a single transition. The final state supplies the existing raw evaluator's initial call.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.Initializer

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput Cslib.TreeEval.Ary.Packed
open scoped ConcreteSupplier RawController RawController.Query

/-- Actual runtime arguments and selected chunk width/count, alphabet and field modulus. -/
structure Metadata where
  /-- Runtime input length, block width, schedule number and horizon. -/
  args : ScheduleSearch.StartArgs
  /-- Selected packed parameters `(chunkWidth, chunkCount, alphabet, fieldModulus)`. -/
  parameters : ℕ × ℕ × ℕ × ℕ
  deriving @[expose] DecidableEq

/-- Retained metadata, cursor, accumulated padded bank and assignment capacity. -/
structure State where
  /-- Selected runtime arguments and packed parameters. -/
  metadata : Metadata
  /-- Number of padded bank cells allocated so far. -/
  cursor : ℕ
  /-- Accumulated padded zero-cell bank prefix. -/
  bank : List ℕ
  /-- Accumulated assignment capacity across child-coordinate clocks. -/
  limit : ℕ
  deriving @[expose] DecidableEq

/-- Binary pair encoding of runtime `args` followed by packed `parameters`. -/
enc_structure encMetadata : Metadata where
  args : ScheduleSearch.encStartArgs, parameters : encParameters

/-- Right-nested binary encoding of `metadata`, `cursor`, `bank`, and `limit`. -/
enc_structure encState : State where
  metadata : encMetadata, cursor : encNat, bank : (encList encNat), limit : encNat

/-- Compute selected packing metadata without allocating the bank or assignment capacity. -/
@[expose] def prepare (k s : ℕ) (args : ScheduleSearch.StartArgs) : State :=
  ⟨⟨args, parameters (k * 3 + 1) (Encoding.width k s args.blockWidth)⟩, 0, [], 1⟩

/-- Append one padded zero cell and grow capacity only during actual child-coordinate clocks. -/
@[expose] def step (k : ℕ) (state : State) : State :=
  let (_, r, alphabet, p) := state.metadata.parameters
  let d := k * 3 + 1
  if state.cursor < (d + 1) * r then
    ⟨state.metadata, state.cursor + 1, state.bank ++ [p],
      if state.cursor < d * r then state.limit * alphabet else state.limit⟩
  else state

/-- Fixed empty halted template; actual runtime initialization starts through `runFrom`. -/
@[expose] def template : State := ⟨⟨⟨0, 0, 0, 0⟩, (0, 0, 0, 0)⟩, 0, [], 1⟩

/-- Silent streamed bank construction with one cell appended per physical clock. -/
@[expose] def machine (k : ℕ) : QueryMachine State where
  init := template
  query _ := 0
  next := fun (state, _) => step k state
  emit _ := []
  halted := fun state =>
    let (_, r, _, _) := state.metadata.parameters
    decide (((k * 3 + 1) + 1) * r ≤ state.cursor)
  finish _ := []

/-- Read the concrete evaluator's actual runtime initial caller from the completed bank. -/
@[expose] def result (k : ℕ) (state : State) :
    RawController.Query.Context ConcreteSupplier.Context :=
  let args := state.metadata.args
  let (m, r, alphabet, p) := state.metadata.parameters
  ⟨⟨args.inputLength, args.blockWidth, args.schedule, args.horizon, m, alphabet, state.limit⟩,
    ⟨p, k * 3 + 1, r⟩, ⟨state.bank, [], some (1, 0)⟩⟩

attribute [local fun_prop] ScheduleSearch.encStartArgs_inputLength_budget
  ScheduleSearch.encStartArgs_blockWidth_budget ScheduleSearch.encStartArgs_schedule_budget
  ScheduleSearch.encStartArgs_horizon_budget

/-- Preparing selected runtime metadata is linear in actual binary argument storage. -/
theorem prepare_inSpace (k s : ℕ) :
    ComputableInSpaceWithOutput (prepare k s) ScheduleSearch.encStartArgs encState
      (fun a => (ScheduleSearch.encStartArgs a).length) := by
  have := Encoding.width_inSpace k s
  have := budget_comp_linear parameters_inSpace (by space : ComputableInSpaceWithOutput
    (fun a : ScheduleSearch.StartArgs => (k * 3 + 1, Encoding.width k s a.blockWidth))
    ScheduleSearch.encStartArgs (encProd encNat encNat)
    fun a => (ScheduleSearch.encStartArgs a).length)
  space [prepare]

/-- Each streamed update uses space linear in its actual accumulated state. -/
theorem step_inSpace (k : ℕ) : ComputableInSpaceWithOutput (step k) encState encState
    (fun a => (encState a).length) := by
  space [step]

/-- Extract the actual evaluator header, padded bank and initial call mode natively. -/
theorem result_inSpace (k : ℕ) : ComputableInSpaceWithOutput (result k) encState
    (RawController.Query.encContext ConcreteSupplier.encContext)
    (fun a => (encState a).length) := by
  space [result]

/-- Native linear-space certificates for all five components of `machine`. -/
theorem machine_linearSpace (k : ℕ) : (machine k).LinearSpace encState where
  query := budget_const 0
  next := by
    have := step_inSpace k
    space [machine]
  emit := budget_const []
  halted := by space [machine]
  finish := budget_const []

end Turing.MultiTapePTM.BlockComputation.Initializer
