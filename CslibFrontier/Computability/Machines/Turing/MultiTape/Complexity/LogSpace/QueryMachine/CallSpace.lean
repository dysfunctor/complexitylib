/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.Call
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Tactic.Space

/-!
# Native space certificates for same-input calls

The composite stores a caller state or a suspended caller paired with a callee state, encoded by
`Turing.QueryMachine.encWithCalls`. These component certificates charge that compact encoded
state, independently of the original read-only input. Calls return the callee state; they do not
accumulate its output stream.
-/

public section

namespace Turing.QueryMachine

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

variable {σ τ : Type} (M : QueryMachine σ) (N : QueryMachine τ)
  (request : σ → Option τ) (resume : σ → τ → σ)
  (encS : σ ↪ List Bool) (encT : τ ↪ List Bool)

/-- The encoding of the states of `M.withCalls N request resume`: one tag bit, then either a
caller state (`.inl s`) or a suspended caller paired with the callee state (`.inr (s, t)`), with
the caller framed. -/
abbrev encWithCalls : σ ⊕ (σ × τ) ↪ List Bool := encSum encS (encProd encS encT)

/-- A caller state pays only its payload and the sum tag. -/
theorem withCalls_encoding_inl_length (s : σ) :
    (encWithCalls encS encT (.inl s)).length = (encS s).length + 1 := rfl

/-- A suspended call stores one caller and one callee, with explicit framing overhead. -/
theorem withCalls_encoding_inr_length (s : σ) (t : τ) :
    (encWithCalls encS encT (.inr (s, t))).length =
      2 * (encS s).length + (encT t).length + 2 := by
  simp only [encSum_inr, List.length_cons, length_encProd]
  omega

/-- The composite halt test uses only the caller's halt test. -/
theorem withCalls_halted_inSpace
    (hhalted : ComputableInSpaceWithOutput M.halted encS encBool fun s => (encS s).length) :
    ComputableInSpaceWithOutput (M.withCalls N request resume).halted
      (encWithCalls encS encT) encBool
      (fun s => (encWithCalls encS encT s).length) := by
  space [withCalls]

/-- Only the caller contributes the final output word. -/
theorem withCalls_finish_inSpace
    (hfinish : ComputableInSpaceWithOutput M.finish encS encBits fun s => (encS s).length) :
    ComputableInSpaceWithOutput (M.withCalls N request resume).finish
      (encWithCalls encS encT) encBits
      (fun s => (encWithCalls encS encT s).length) := by
  space [withCalls]

/-- A call queries the original input through its active machine, without copying that input. -/
theorem withCalls_query_inSpace
    (hqueryM : ComputableInSpaceWithOutput M.query encS encNat fun s => (encS s).length)
    (hqueryN : ComputableInSpaceWithOutput N.query encT encNat fun t => (encT t).length)
    (hrequest : ComputableInSpaceWithOutput request encS (encSilentOption encT)
      fun s => (encS s).length) :
    ComputableInSpaceWithOutput (M.withCalls N request resume).query
      (encWithCalls encS encT) encNat
      (fun s => (encWithCalls encS encT s).length) := by
  space [withCalls]

/-- The callee output stream is discarded, so only ordinary caller steps emit. -/
theorem withCalls_emit_inSpace
    (hemit : ComputableInSpaceWithOutput M.emit (encStateRead encS) encBits
      fun p => (encStateRead encS p).length)
    (hrequest : ComputableInSpaceWithOutput request encS (encSilentOption encT)
      fun s => (encS s).length) :
    ComputableInSpaceWithOutput (M.withCalls N request resume).emit
      (encStateRead (encWithCalls encS encT)) encBits
      (fun p => (encStateRead (encWithCalls encS encT) p).length) := by
  space [withCalls]

/-- Entering, running and returning from a call preserve linear compact-state space. -/
theorem withCalls_next_inSpace
    (hnextM : ComputableInSpaceWithOutput M.next (encStateRead encS) encS
      fun p => (encStateRead encS p).length)
    (hnextN : ComputableInSpaceWithOutput N.next (encStateRead encT) encT
      fun p => (encStateRead encT p).length)
    (hhaltedN : ComputableInSpaceWithOutput N.halted encT encBool fun t => (encT t).length)
    (hrequest : ComputableInSpaceWithOutput request encS (encSilentOption encT)
      fun s => (encS s).length)
    (hresume : ComputableInSpaceWithOutput (fun p : σ × τ => resume p.1 p.2)
      (encProd encS encT) encS fun p => (encProd encS encT p).length) :
    ComputableInSpaceWithOutput (M.withCalls N request resume).next
      (encStateRead (encWithCalls encS encT)) (encWithCalls encS encT)
      (fun p => (encStateRead (encWithCalls encS encT) p).length) := by
  space [withCalls]

end Turing.QueryMachine
