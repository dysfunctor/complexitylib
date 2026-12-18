/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayCheckedGate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Encoding.NativeDecode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Space

/-!
# Packed numeric answers from returned replay states

The supplier retains a binary chunk width and requested chunk index beside the checked local
replay state. Its query machine is silent: the interpolation caller extracts one numeric answer
from the returned state, rather than storing a callee output stream. Extraction reads only a
slice of the already paid Boolean gate result, including a zero-padded final partial chunk.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.QueryReplay.SupplierChunk

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

variable {k s : ℕ} {Q : Type}

/-- Runtime chunk width and requested chunk index. -/
structure Context where
  /-- Requested chunk width in bits. -/
  chunkWidth : ℕ
  /-- Requested chunk index. -/
  chunk : ℕ
  deriving @[expose] DecidableEq

/-- Retained packed-answer metadata and the actual checked replay state. -/
structure State (k : ℕ) (Q : Type) where
  /-- Retained chunk width and requested chunk index. -/
  context : Context
  /-- Active checked replay gate state. -/
  gate : CheckedGate.State k Q

/-- Binary encoding of `(chunkWidth, chunk)`: framed binary chunk width (`encNat`) followed by
binary chunk index (`encNat`). -/
enc_structure encContext : Context where
  chunkWidth : encNat, chunk : encNat

/-- Replay on the same original input, retaining packed-answer metadata without an output
stream. Actual input-dependent initial states are supplied by the caller. -/
@[expose] noncomputable def machine (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    QueryMachine (State k Q) where
  init := ⟨⟨0, 0⟩, (CheckedGate.machine M e).init⟩
  query := fun s => (CheckedGate.machine M e).query s.gate
  next := fun (s, symbol) =>
    ⟨s.context, (CheckedGate.machine M e).next (s.gate, symbol)⟩
  emit _ := []
  halted := fun s => (CheckedGate.machine M e).halted s.gate
  finish _ := []

/-- Extract one numeric packed chunk from the returned checked gate state. Reading a partial
final chunk implicitly pads the missing high bits with zero. -/
@[expose] noncomputable def answer (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (s : State k Q) :
    ℕ :=
  Encoding.NativeDecode.readNat ((CheckedGate.machine M e).finish s.gate)
    (s.context.chunk * s.context.chunkWidth) s.context.chunkWidth

variable [Finite Q]

noncomputable section

/-- Binary encoding of `(context, gate)`: framed chunk metadata (`encContext`) followed by the
active checked replay gate state (`CheckedGate.encState`). -/
enc_structure encState : State k Q where
  context : encContext, gate : (CheckedGate.encState (k := k) (Q := Q))

end

/-- Queries are delegated to the checked original-input replay. -/
theorem machine_query_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (machine M e).query encState encNat
      (fun a => (encState a).length) := by
  have := CheckedGate.machine_query_inSpace M e
  space [machine]

/-- Transitions retain chunk metadata and charge the complete active state. -/
theorem machine_next_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (machine M e).next
      (encProd encState (encSilentOption encBool)) encState
      (fun a => (encProd encState (encSilentOption encBool) a).length) := by
  have := CheckedGate.machine_next_inSpace M e
  space [machine]

/-- Intermediate output is empty; numeric answers are read from returned states. -/
theorem machine_emit_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (machine M e).emit
      (encProd encState (encSilentOption encBool)) encBits
      (fun a => (encProd encState (encSilentOption encBool) a).length) :=
  budget_const []

/-- Stopping is exactly that of the checked replay. -/
theorem machine_halted_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (machine M e).halted encState encBool
      (fun a => (encState a).length) := by
  have := CheckedGate.machine_halted_inSpace M e
  space [machine]

/-- The query-machine finish stream is empty, because the caller consumes `answer` instead. -/
theorem machine_finish_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (machine M e).finish encState encBits
      (fun a => (encState a).length) :=
  budget_const []

/-- Packed-answer extraction uses native space linear in the actual returned-state storage.
Neither the chunk width nor its offset causes allocation of its numeric magnitude. -/
theorem answer_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (answer M e) encState encNat (fun a => (encState a).length) := by
  have := CheckedGate.machine_finish_inSpace M e
  have := Encoding.NativeDecode.readNat_inSpace
  space [answer]

omit [Finite Q] in
/-- Retained answer metadata does not change physical replay transitions. -/
theorem runFrom_eq (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool)
    (context : Context) (q : CheckedGate.State k Q) (t : ℕ) :
    (machine M e).runFrom w ⟨context, q⟩ t =
      ⟨context, (CheckedGate.machine M e).runFrom w q t⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [QueryMachine.runFrom_succ, ih, QueryMachine.runFrom_succ]
    simp only [QueryMachine.step, machine, QueryMachine.read]
    by_cases h : (CheckedGate.machine M e).halted
        ((CheckedGate.machine M e).runFrom w q t) = true
    · simp [h]
    · simp [h]

end Turing.MultiTapePTM.BlockComputation.QueryReplay.SupplierChunk
