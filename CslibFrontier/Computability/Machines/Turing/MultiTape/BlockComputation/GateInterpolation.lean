/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplaySupplierChunkInit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.LinearSpace
public import CslibFrontier.Computability.TreeEval.Ary.Packed.QueryGateSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Space

/-!
# Native interpolation with checked block-table calls

The interpolation loop retains actual binary simulation metadata and asks the checked numeric
supplier for one table value at each assignment counter. The supplier receives the loop's
stored limit and current counter, rather than a precomputed table. The original input remains
the shared query input throughout both machines.

The fixed template initializes only an unused default state. Every runtime parameter is read
from an explicitly supplied caller state; changing the template does not affect `runFrom`.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.QueryReplay.Interpolation

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput
open Cslib.TreeEval.Ary.Packed

variable {k s : ℕ} {Q : Type}

/-- Input length, block width, schedule, interval, chunk width/index and padded child stride. -/
structure Context where
  /-- Original input length. -/
  inputLength : ℕ
  /-- Simulation block width. -/
  blockWidth : ℕ
  /-- Enumerated schedule number. -/
  schedule : ℕ
  /-- Interval being evaluated. -/
  interval : ℕ
  /-- Number of bits in a packed chunk. -/
  chunkWidth : ℕ
  /-- Requested output chunk. -/
  chunk : ℕ
  /-- Padded child stride. -/
  stride : ℕ

/-- Binary supplier metadata, in the original seven-field framed order. -/
enc_structure encContext : Context where
  inputLength : encNat, blockWidth : encNat, schedule : encNat, interval : encNat,
  chunkWidth : encNat, chunk : encNat, stride : encNat

/-- A running interpolation caller, or that caller suspended beside one table supplier. -/
abbrev State (k : ℕ) (Q : Type) :=
  QueryGate.State Context ⊕ (QueryGate.State Context × SupplierChunk.State k Q)

/-- Initialize the next actual table request from stored metadata, limit and counter. -/
@[expose] noncomputable def start (e : Q ≃ Fin s) (st : QueryGate.State Context) :
    SupplierChunk.State k Q :=
  let context := st.params.context
  SupplierChunk.prepare e ⟨⟨context.chunkWidth, context.chunk⟩,
    { inputLength := context.inputLength
      blockWidth := context.blockWidth
      schedule := context.schedule
      interval := context.interval
      limit := st.params.limit
      counter := st.counter
      stride := context.stride }⟩

/-- Default metadata affects only `init`; actual interpolation states are prepared separately. -/
@[expose] def template : QueryGate.Params Context :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0⟩, [], 0⟩

/-- Fresh caller counters for actual prepared parameters, rather than the template metadata. -/
@[expose] def initial : QueryGate.Params Context → State k Q :=
  fun q => .inl (QueryGate.initial q)

/-- One fixed machine executes interpolation using actual runtime parameters in its state. -/
@[expose] noncomputable def machine (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    QueryMachine (State k Q) :=
  QueryGate.machine template (SupplierChunk.machine M e) (start e) (SupplierChunk.answer M e)

variable [Finite Q]

/-- Both the suspended caller and the complete numeric supplier storage are explicit. -/
@[expose] noncomputable def encState : State k Q ↪ List Bool :=
  QueryGate.encMachineState encContext (SupplierChunk.encState (k := k) (Q := Q))

open scoped QueryGate Supplier in
/-- Actual interpolation parameters initialize their caller state in native linear space. -/
theorem initial_inSpace : ComputableInSpaceWithOutput (initial (k := k) (Q := Q))
    (QueryGate.encParams encContext) encState
      (fun a => (QueryGate.encParams encContext a).length) := by
  unfold encState QueryGate.encMachineState
  space [initial, QueryGate.initial]

open scoped QueryGate Supplier SupplierChunk in
/-- Preparing each table request uses native space linear in the actual caller storage. -/
theorem start_inSpace (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (start (k := k) e) (QueryGate.encState encContext)
      SupplierChunk.encState (fun a => (QueryGate.encState encContext a).length) := by
  have := SupplierChunk.prepare_inSpace (k := k) e
  space [start]

/-- Native linear-space certificates for all five components of `machine`, charging supplier
initialization, table steps and answer extraction. -/
theorem machine_linearSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    (machine M e).LinearSpace encState where
  query := QueryGate.machine_query_inSpace _ _ _ _ _ _
    (SupplierChunk.machine_query_inSpace M e) (start_inSpace e)
  next := QueryGate.machine_next_inSpace _ _ _ _ _ _
    (SupplierChunk.machine_next_inSpace M e) (SupplierChunk.machine_halted_inSpace M e)
    (start_inSpace e) (SupplierChunk.answer_inSpace M e)
  emit := QueryGate.machine_emit_inSpace _ _ _ _ _ _ (start_inSpace e)
  halted := QueryGate.machine_halted_inSpace _ _ _ _ _ _
  finish := QueryGate.machine_finish_inSpace _ _ _ _ _ _

omit [Finite Q] in
/-- The fixed template has no effect on executions from actual runtime caller states. -/
theorem machine_runFrom_eq_params (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s)
    (q : QueryGate.Params Context) (w : List Bool) (state : State k Q) (t : ℕ) :
    (machine M e).runFrom w state t =
      (QueryGate.machine q (SupplierChunk.machine M e) (start e)
        (SupplierChunk.answer M e)).runFrom w state t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [QueryMachine.runFrom_succ, ih, QueryMachine.runFrom_succ]
    rfl

end Turing.MultiTapePTM.BlockComputation.QueryReplay.Interpolation
