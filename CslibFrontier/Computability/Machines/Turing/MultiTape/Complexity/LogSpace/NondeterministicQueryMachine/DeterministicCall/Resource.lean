/-
Copyright (c) 2026 Christian Reitwiessner, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.DeterministicCall
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.Routines
import CslibFrontier.Tactic.Space

/-!
# Workspace for deterministic calls in a binary-choice query machine

The rejecting-choice adapter stores an optional deterministic state. Its transition keeps
the original optional read, and a true selector discards the state. The adapted query,
transition, and halt test use linear workspace when the deterministic operations do.
-/

public section

namespace Turing.QueryMachine

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput
open NondeterministicQueryMachine (encReadChoice)

/-- The rejecting-choice adapter preserves linear workspace for the query, transition and
halt test. The transition input carries the original optional read and the binary selector. -/
theorem withRejectingChoice_parts_inSpace {τ : Type} (M : QueryMachine τ)
    (encS : τ ↪ List Bool)
    (hq : ComputableInSpaceWithOutput M.query encS encNat fun s => (encS s).length)
    (hn : ComputableInSpaceWithOutput M.next (encStateRead encS) encS fun p =>
      (encStateRead encS p).length)
    (hh : ComputableInSpaceWithOutput M.halted encS encBool fun s => (encS s).length) :
    let B := M.withRejectingChoice
    let enc := encSilentOption encS
    let encNext := encProd enc encReadChoice
    ComputableInSpaceWithOutput B.query enc encNat (fun s => (enc s).length) ∧
    ComputableInSpaceWithOutput B.next encNext enc (fun p => (encNext p).length) ∧
    ComputableInSpaceWithOutput B.halted enc encBool (fun s => (enc s).length) := by
  intro B enc encNext
  exact ⟨by space [B, withRejectingChoice], by space [B, withRejectingChoice, Option.map],
    by space [B, withRejectingChoice]⟩

end Turing.QueryMachine
