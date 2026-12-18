/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.Dispatch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.Routines
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Tactic.Space

/-!
# Workspace for query-machine dispatch

The step input encodes a framed tagged callback state followed by the shared optional read bit
and selector. Encoded sum case analysis forwards that pair to the selected step and restores the
same tag on its output.
-/

public section

namespace Turing.NondeterministicQueryMachine

open MultiTapeTM ComputableInSpaceWithOutput

/-- Linear-space callback steps give a linear-space dispatched step with the same read and
selector encoding. -/
theorem dispatch_next_inSpace {σ τ : Type}
    (left : NondeterministicQueryMachine σ) (right : NondeterministicQueryMachine τ)
    (encL : σ ↪ List Bool) (encR : τ ↪ List Bool)
    (hleft : ComputableInSpaceWithOutput left.next (encProd encL encReadChoice) encL
      fun p => (encProd encL encReadChoice p).length)
    (hright : ComputableInSpaceWithOutput right.next (encProd encR encReadChoice) encR
      fun p => (encProd encR encReadChoice p).length) :
    ComputableInSpaceWithOutput (left.dispatch right).next
      (encProd (encSum encL encR) encReadChoice)
      (encSum encL encR) fun p => (encProd (encSum encL encR) encReadChoice p).length := by
  space [dispatch]

end Turing.NondeterministicQueryMachine
