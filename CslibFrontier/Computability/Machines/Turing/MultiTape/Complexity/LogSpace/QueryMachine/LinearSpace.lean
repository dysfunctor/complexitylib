/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.CallSpace
import CslibFrontier.Tactic.Space

/-!
# Bundled linear-space certificates for query machines

A query machine (`Turing.QueryMachine`) enters the multi-pass space compiler with five
native linear-space certificates for its `query`, `next`, `emit`, `halted` and `finish`
components. `Turing.QueryMachine.LinearSpace` bundles all five obligations relative to a state
encoding so composite machines pass and construct them together instead of repeating five
separate theorems per machine.

## Main definitions

* `Turing.QueryMachine.LinearSpace`: bundled native linear-space certificates for all five
  components of a query machine.

## Main results

* `Turing.QueryMachine.LinearSpace.withCalls`: linear-space certificates for a same-input
  subroutine composition (`QueryMachine.withCalls`).
* `Turing.QueryMachine.LinearSpace.sumHandoff`: linear-space certificates for a two-phase
  machine that hands off from one phase to another on a sum state space.
-/

public section

namespace Turing.QueryMachine

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

/-- Native linear-space certificates for all five components of a query machine `M`
with respect to a state encoding `encS`. -/
structure LinearSpace {σ : Type} (M : QueryMachine σ) (encS : σ ↪ List Bool) : Prop where
  /-- Queries use space linear in the encoded state. -/
  query : ComputableInSpaceWithOutput M.query encS encNat (fun s => (encS s).length)
  /-- Transitions use space linear in the encoded state and read bit. -/
  next : ComputableInSpaceWithOutput M.next (encStateRead encS) encS
    (fun p => (encStateRead encS p).length)
  /-- Step emissions use space linear in the encoded state and read bit. -/
  emit : ComputableInSpaceWithOutput M.emit (encStateRead encS) encBits
    (fun p => (encStateRead encS p).length)
  /-- The halting test uses space linear in the encoded state. -/
  halted : ComputableInSpaceWithOutput M.halted encS encBool (fun s => (encS s).length)
  /-- Final output emission uses space linear in the encoded state. -/
  finish : ComputableInSpaceWithOutput M.finish encS encBits (fun s => (encS s).length)

/-- Same-input subroutine calls preserve linear-space component certificates. -/
theorem LinearSpace.withCalls {σ τ : Type} {M : QueryMachine σ} {N : QueryMachine τ}
    {request : σ → Option τ} {resume : σ → τ → σ}
    {encS : σ ↪ List Bool} {encT : τ ↪ List Bool}
    (hM : M.LinearSpace encS)
    (hqueryN : ComputableInSpaceWithOutput N.query encT encNat (fun t => (encT t).length))
    (hnextN : ComputableInSpaceWithOutput N.next (encStateRead encT) encT
      (fun p => (encStateRead encT p).length))
    (hhaltedN : ComputableInSpaceWithOutput N.halted encT encBool (fun t => (encT t).length))
    (hrequest : ComputableInSpaceWithOutput request encS (encSilentOption encT)
      (fun s => (encS s).length))
    (hresume : ComputableInSpaceWithOutput (fun p : σ × τ => resume p.1 p.2)
      (encProd encS encT) encS (fun p => (encProd encS encT p).length)) :
    (M.withCalls N request resume).LinearSpace (encWithCalls encS encT) where
  query := withCalls_query_inSpace M N request resume encS encT hM.query hqueryN hrequest
  next := withCalls_next_inSpace M N request resume encS encT hM.next hnextN hhaltedN
    hrequest hresume
  emit := withCalls_emit_inSpace M N request resume encS encT hM.emit hrequest
  halted := withCalls_halted_inSpace M N request resume encS encT hM.halted
  finish := withCalls_finish_inSpace M N request resume encS encT hM.finish

/-- Linear-space certificates for a two-phase machine that runs `M₁` until it halts,
hands off via `resume`, and continues in `M₂` with silent intermediate steps. -/
theorem LinearSpace.sumHandoff {σ τ : Type} (init : σ ⊕ τ)
    {M₁ : QueryMachine σ} {M₂ : QueryMachine τ} {resume : σ → τ}
    {finish : σ ⊕ τ → List Bool} {encS : σ ↪ List Bool} {encT : τ ↪ List Bool}
    (hquery₁ : ComputableInSpaceWithOutput M₁.query encS encNat (fun s => (encS s).length))
    (hnext₁ : ComputableInSpaceWithOutput M₁.next (encStateRead encS) encS
      (fun p => (encStateRead encS p).length))
    (hhalted₁ : ComputableInSpaceWithOutput M₁.halted encS encBool (fun s => (encS s).length))
    (hquery₂ : ComputableInSpaceWithOutput M₂.query encT encNat (fun t => (encT t).length))
    (hnext₂ : ComputableInSpaceWithOutput M₂.next (encStateRead encT) encT
      (fun p => (encStateRead encT p).length))
    (hhalted₂ : ComputableInSpaceWithOutput M₂.halted encT encBool (fun t => (encT t).length))
    (hresume : ComputableInSpaceWithOutput resume encS encT (fun s => (encS s).length))
    (hfinish : ComputableInSpaceWithOutput finish (encSum encS encT) encBits
      (fun s => (encSum encS encT s).length)) :
    ({ init := init
       query := Sum.elim M₁.query M₂.query
       next := fun (state, symbol) => state.elim
         (fun s => if M₁.halted s then .inr (resume s) else .inl (M₁.next (s, symbol)))
         (fun t => .inr (M₂.next (t, symbol)))
       emit := fun _ => []
       halted := Sum.elim (fun _ => false) M₂.halted
       finish := finish } : QueryMachine (σ ⊕ τ)).LinearSpace (encSum encS encT) where
  query := by space
  next := by space
  emit := budget_const []
  halted := by space
  finish := hfinish

end Turing.QueryMachine
