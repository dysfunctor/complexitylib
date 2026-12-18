/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.GateVectorBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.NodeReply
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.NormalizePoint
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
import CslibFrontier.Tactic.Space

/-!
# Native gate replies at implicit addresses

An actual implicit address selects either a paid initial-source vector or the complete native
interpolation machine. Invalid and nongate addresses return an empty reply. Interpolation uses
the schedule and interval resolved from the address, with the actual stored point reduced modulo
its retained modulus. All branches use the raw evaluator's existing reply format.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.QueryReplay.GateReply

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput Cslib.TreeEval.Ary.Packed
open scoped RawController ImplicitPath InitialVector QueryGate Interpolation GateVector
  NormalizePoint

variable {k s : ℕ} {Q : Type}

/-- An actual implicit address and actual interpolation parameters with output count. -/
structure Args where
  /-- Implicit block-tree address (`schedule`, `horizon`, and child-number `path`). -/
  address : ImplicitPath.WalkArgs
  /-- Interpolation parameters and requested output coordinate count. -/
  params : GateVector.Params

/-- A completed immediate reply or the complete active interpolation-vector state. -/
abbrev State (k : ℕ) (Q : Type) := RawController.Reply ⊕ GateVector.State k Q

/-- Resolve interval metadata and normalize the retained field point. -/
@[expose] def prepare (k : ℕ) (a : Args) : GateVector.Params :=
  ⟨{ a.params.gate with
    context := { a.params.gate.context with
      schedule := a.address.schedule
      interval := ImplicitPath.walk k a.address - 1
      chunk := 0 }
    point := NormalizePoint.normalize a.params.gate.grid.modulus a.params.gate.point },
    a.params.count⟩

/-- Immediate nongate rejection, paid source padding, or a fresh positive-interval vector. -/
@[expose] def initial (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (a : Args) : State k Q :=
  if ImplicitNode.classify k a.address = 2 then
    if ImplicitPath.walk k a.address = 0 then
      .inl ⟨0, InitialVector.values M e
        ⟨a.params.gate.limit, a.params.gate.context.chunkWidth, a.params.count⟩⟩
    else .inr (GateVector.initial (prepare k a))
  else .inl ⟨0, []⟩

/-- The immediate branch halts; the active branch runs on the same original input. -/
@[expose] noncomputable def machine (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    QueryMachine (State k Q) where
  init := .inl ⟨0, []⟩
  query := Sum.elim (fun _ => 0) (GateVector.machine M e).query
  next := fun (q, symbol) => q.elim (fun reply => .inl reply)
    (fun active => .inr ((GateVector.machine M e).next (active, symbol)))
  emit _ := []
  halted := Sum.elim (fun _ => true) (GateVector.machine M e).halted
  finish _ := []

/-- Read the retained completed vector without constructing an uncharged return word. -/
@[expose] def answer : State k Q → RawController.Reply :=
  Sum.elim id (Sum.elim (fun st => ⟨0, st.values⟩) (fun _ => ⟨0, []⟩))

/-- Binary encoding of `(address, params)`: framed implicit-path address
(`ImplicitPath.encWalkArgs`) followed by gate-vector parameters (`GateVector.encParams`). -/
enc_structure encArgs : Args where
  address : ImplicitPath.encWalkArgs, params : GateVector.encParams

variable [Finite Q]

/-- Immediate replies and active states each retain their actual payload. -/
@[expose] noncomputable def encState : State k Q ↪ List Bool :=
  encSum RawController.encReply (GateVector.encState (k := k) (Q := Q))

/-- Preparing the actual point and resolved interval uses native linear local space. -/
theorem prepare_inSpace : ComputableInSpaceWithOutput (prepare k) encArgs GateVector.encParams
    (fun a => (encArgs a).length) := by
  have := ImplicitPath.walk_inSpace k
  have : ComputableInSpaceWithOutput (fun a : Args =>
      NormalizePoint.normalize a.params.gate.grid.modulus a.params.gate.point)
      encArgs (encList encNat) (fun a => (encArgs a).length) :=
    budget_comp_linear (f := fun a : Args => ⟨a.params.gate.grid.modulus, a.params.gate.point⟩)
      NormalizePoint.normalize_inSpace (by space)
  space [prepare]

/-- Dispatch and paid source construction use the actual encoded arguments. -/
theorem initial_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (initial M e) encArgs encState (fun a => (encArgs a).length) := by
  have := ImplicitNode.classify_inSpace k
  have := ImplicitPath.walk_inSpace k
  have := InitialVector.values_inSpace M e
  have := GateVector.initial_inSpace (k := k) (Q := Q)
  have := prepare_inSpace (k := k)
  space [initial, encState]

/-- Reading a reply retains the existing raw-controller encoding. -/
theorem answer_inSpace : ComputableInSpaceWithOutput (answer (k := k) (Q := Q)) encState
    RawController.encReply (fun a => (encState a).length) := by
  space [answer, encState]

/-- Native linear-space certificates for all five components of `machine`, covering immediate
replies and active gate-vector execution. -/
theorem machine_linearSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    (machine M e).LinearSpace encState := by
  have hvec := GateVector.machine_linearSpace M e
  have := hvec.query
  have := hvec.next
  have := hvec.halted
  exact
    { query := by space [machine, encState]
      next := by space [machine, encState]
      emit := budget_const []
      halted := by space [machine, encState]
      finish := budget_const [] }

end Turing.MultiTapePTM.BlockComputation.QueryReplay.GateReply
