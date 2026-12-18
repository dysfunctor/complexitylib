/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.GateInterpolation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.CallSpace
import CslibFrontier.Tactic.Space

/-!
# Streaming complete packed gate vectors

The caller retains interpolation parameters, an output-coordinate cursor and one accumulated
output prefix. Each coordinate invokes the same native interpolation machine on the original
query input. Returned values are reduced modulo the retained modulus before one element is
appended. No runtime-length vector is allocated by initialization.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.QueryReplay.GateVector

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput
open Cslib.TreeEval.Ary.Packed
open scoped QueryGate Interpolation

variable {k s : ℕ} {Q : Type}

/-- Actual interpolation parameters and the number of requested output coordinates. -/
structure Params where
  /-- Interpolation parameters (context, grid, point, and loop limit) for each coordinate call. -/
  gate : QueryGate.Params Interpolation.Context
  /-- Number of requested output coordinates. -/
  count : ℕ

/-- Parameters, the next coordinate and the already returned coordinate prefix. -/
structure CallerState where
  /-- Interpolation parameters and requested coordinate count. -/
  params : Params
  /-- Next output coordinate cursor. -/
  chunk : ℕ
  /-- Already returned coordinate prefix. -/
  values : List ℕ

/-- A vector caller, or one suspended vector caller beside its interpolation callee. -/
abbrev State (k : ℕ) (Q : Type) :=
  CallerState ⊕ (CallerState × Interpolation.State k Q)

/-- Change only the output-coordinate field of actual interpolation metadata. -/
@[expose] def setChunk (params : QueryGate.Params Interpolation.Context) (chunk : ℕ) :
    QueryGate.Params Interpolation.Context :=
  { params with context := { params.context with chunk := chunk } }

/-- Initialize one coordinate's interpolation from the caller's actual stored parameters. -/
@[expose] def start (st : CallerState) : Interpolation.State k Q :=
  Interpolation.initial (setChunk st.params.gate st.chunk)

/-- Read a completed interpolation accumulator; suspended states have no returned answer. -/
@[expose] def answer : Interpolation.State k Q → ℕ :=
  Sum.elim (fun st => st.acc) (fun _ => 0)

/-- Return one reduced coordinate and advance without retaining the callee. -/
@[expose] def resume (st : CallerState) (returned : Interpolation.State k Q) : CallerState :=
  ⟨st.params, st.chunk + 1, st.values ++ [answer returned % st.params.gate.grid.modulus]⟩

/-- Request another coordinate exactly while the output cursor is below the runtime count. -/
@[expose] def request (st : CallerState) : Option (Interpolation.State k Q) :=
  if st.chunk < st.params.count then some (start st) else none

/-- The default caller is halted; actual states are supplied through `initial`. -/
@[expose] def caller : QueryMachine CallerState where
  init := ⟨⟨Interpolation.template, 0⟩, 0, []⟩
  query _ := 0
  next := Prod.fst
  emit _ := []
  halted := fun st => decide (st.params.count ≤ st.chunk)
  finish _ := []

/-- One fixed vector machine reuses one interpolation callee at a time. -/
@[expose] noncomputable def machine (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    QueryMachine (State k Q) :=
  caller.withCalls (Interpolation.machine M e) request resume

/-- Actual parameters start with an empty prefix and zero cursor. -/
@[expose] def initial (params : Params) : State k Q := .inl ⟨params, 0, []⟩

/-- Binary encoding of `(gate, count)`: framed interpolation parameters
(`QueryGate.encParams Interpolation.encContext`) followed by binary output count (`encNat`). -/
enc_structure encParams : Params where
  gate : (QueryGate.encParams Interpolation.encContext), count : encNat

/-- Binary encoding of `(params, (chunk, values))`: retained parameters (`encParams`), binary
coordinate cursor (`encNat`), and framed natural-number prefix (`encList encNat`). -/
enc_structure encCaller : CallerState where
  params : encParams, chunk : encNat, values : (encList encNat)

variable [Finite Q]

/-- A suspended caller pays for its complete interpolation state. -/
@[expose] noncomputable def encState : State k Q ↪ List Bool :=
  encSum encCaller (encProd encCaller Interpolation.encState)

/-- Replacing the requested chunk retains the actual point and assignment limit. -/
theorem setChunk_inSpace : ComputableInSpaceWithOutput (fun a => setChunk a.1 a.2)
    (encProd (QueryGate.encParams Interpolation.encContext) encNat)
    (QueryGate.encParams Interpolation.encContext)
    (fun a => (encProd (QueryGate.encParams Interpolation.encContext) encNat a).length) := by
  space [setChunk]

/-- Preparing one coordinate is native in the actual caller-state storage. -/
theorem start_inSpace : ComputableInSpaceWithOutput (start (k := k) (Q := Q)) encCaller
    Interpolation.encState (fun a => (encCaller a).length) := by
  have := Interpolation.initial_inSpace (k := k) (Q := Q)
  have := budget_comp_linear (encIn := encCaller) setChunk_inSpace
    (f := fun a : CallerState => (a.params.gate, a.chunk)) (by space)
  space [start]

/-- Reading a completed accumulator needs no output stream. -/
theorem answer_inSpace : ComputableInSpaceWithOutput (answer (k := k) (Q := Q))
    Interpolation.encState encNat (fun a => (Interpolation.encState a).length) :=
  sumElim (QueryGate.encState_acc_budget _ (budget_id (.refl _))) (budget_const 0)

/-- Resumption charges the appended returned coordinate and the retained output prefix. -/
theorem resume_inSpace : ComputableInSpaceWithOutput
    (fun a : CallerState × Interpolation.State k Q => resume a.1 a.2)
    (encProd encCaller Interpolation.encState) encCaller
    (fun a => (encProd encCaller Interpolation.encState a).length) := by
  have := answer_inSpace (k := k) (Q := Q)
  space [resume]

/-- A call is requested only while a coordinate remains. -/
theorem request_inSpace : ComputableInSpaceWithOutput (request (k := k) (Q := Q)) encCaller
    (encSilentOption Interpolation.encState) (fun a => (encCaller a).length) := by
  have := start_inSpace (k := k) (Q := Q)
  space [request]

/-- Runtime vector parameters initialize only fresh small counters and an empty prefix. -/
theorem initial_inSpace : ComputableInSpaceWithOutput (initial (k := k) (Q := Q)) encParams encState
    (fun a => (encParams a).length) := by
  unfold encState
  space [initial]

/-- Native linear-space certificates for all five components of `machine`, covering entry,
coordinate interpolation calls, resumption and completion. -/
theorem machine_linearSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    (machine M e).LinearSpace encState := by
  have hcaller : caller.LinearSpace encCaller :=
    { query := budget_const 0
      next := fst encCaller (encSilentOption encBool)
      emit := budget_const []
      halted := by space [caller]
      finish := budget_const [] }
  have hinterp := Interpolation.machine_linearSpace M e
  exact hcaller.withCalls hinterp.query hinterp.next hinterp.halted request_inSpace resume_inSpace

end Turing.MultiTapePTM.BlockComputation.QueryReplay.GateVector
