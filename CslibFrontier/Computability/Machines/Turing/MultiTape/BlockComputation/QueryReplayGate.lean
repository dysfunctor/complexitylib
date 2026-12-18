/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayMotion
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Encoding.NativeEncode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Space

/-!
# Native local replay gate with serialized output

The machine retains the signed input-block origin and expected schedule directions beside the
explicit replay state. Replay reads the original input through its query channel and emits no
intermediate output. At completion the motion check chooses success or FAIL, and the actual
returned local windows pay for serialization in either case.

The machine's fixed initial state contains only zeros and empty buffers. Actual local calls
start through the separately charged checked label loader and `QueryMachine.runFrom`.
No input-dependent initialization, label acquisition or original-input length computation is
provided by fixing this machine's template.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.QueryReplay.Gate

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

/-- Positive and negative input-origin parts and the expected direction of every head. -/
structure Context (k : ℕ) where
  /-- Positive part of the signed input-block origin. -/
  positive : ℕ
  /-- Negative part of the signed input-block origin. -/
  negative : ℕ
  /-- Expected schedule direction for the input head and each work head. -/
  expected : Option (Fin k) → SignType

/-- The retained scheduling context and the actual runtime replay configuration. -/
structure State (k : ℕ) (Q : Type) where
  /-- Retained signed input-block origin and expected head directions. -/
  context : Context k
  /-- Active runtime local replay configuration. -/
  config : Config k Q

noncomputable section

variable {k : ℕ}

/-- Binary positive and negative origin parts and fixed finite direction family, in that order;
the first two fields are framed. -/
enc_structure encContext : Context k where
  positive : encNat, negative : encNat,
  expected : (encPi (Index := Option (Fin k)) (encFinite SignType))

end

variable {k s : ℕ} {Q : Type}

/-- Silent replay with a checked motion tag and exact serialized local output. The fixed
initial state is a template; callers separately compute actual `runFrom` starting states. -/
@[expose] noncomputable def machine (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    QueryMachine (State k Q) where
  init := ⟨⟨0, 0, fun _ => .zero⟩, (QueryReplay.machine M).init⟩
  query := fun s => (QueryReplay.machine M).query s.config
  next := fun (s, symbol) => ⟨s.context, (QueryReplay.machine M).next (s.config, symbol)⟩
  emit _ := []
  halted := fun s => (QueryReplay.machine M).halted s.config
  finish := fun s =>
    Encoding.NativeEncode.serialize e
      ⟨s.config.width,
        Motion.valid ⟨s.context.positive, s.context.negative, s.context.expected, s.config⟩,
        rawResult s.config⟩

variable [Finite Q]

noncomputable section

/-- Binary encoding of `(context, config)`: framed scheduling context (`encContext`) followed by
the active runtime replay configuration (`encConfig`). -/
enc_structure encState : State k Q where
  context : (encContext (k := k)), config : (encConfig (k := k) (Q := Q))

end

/-- The original-input query is delegated to the active replay configuration. -/
theorem machine_query_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (machine M e).query encState encNat
      (fun a => (encState a).length) := by
  have := QueryReplay.machine_query_inSpace M
  space [machine]

/-- One replay step retains its context and charges the full current runtime storage. -/
theorem machine_next_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (machine M e).next
      (encProd encState (encSilentOption encBool)) encState
      (fun a => (encProd encState (encSilentOption encBool) a).length) := by
  have := QueryReplay.machine_next_inSpace M
  space [machine]

/-- The gate remains silent until its final serialized result. -/
theorem machine_emit_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (machine M e).emit
      (encProd encState (encSilentOption encBool)) encBits
      (fun a => (encProd encState (encSilentOption encBool) a).length) :=
  budget_const []

/-- Stopping depends on the actual replay duration counter. -/
theorem machine_halted_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (machine M e).halted encState encBool
      (fun a => (encState a).length) := by
  have := QueryReplay.machine_halted_inSpace M
  space [machine]

open scoped Motion Encoding.NativeEncode in
/-- Final output charges motion verification, result extraction and both serialization tags.
The retained windows pay for FAIL as well as success; no callee output stream is stored. -/
theorem machine_finish_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (machine M e).finish encState encBits
      (fun a => (encState a).length) := by
  have := Motion.valid_inSpace (k := k) (Q := Q)
  have := rawResult_inSpace (k := k) (Q := Q)
  have := Encoding.NativeEncode.serialize_bits_inSpace (k := k) e
  space [machine]

end Turing.MultiTapePTM.BlockComputation.QueryReplay.Gate
