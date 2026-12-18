/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleReadSearchSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayProvidersCorrect
import CslibFrontier.Tactic.Space

/-!
# Native provider-port readers

After locating a previous provider interval, the reader computes the target block's port from
streamed positive and negative digit counts. The optional provider port has exactly the meaning
of the functional assembler's `portMap`. Tape count and column offset remain fixed parameters;
the schedule, target interval and port are binary runtime data.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.ScheduleRead

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

/-- Read a target block's port in another interval's window from streamed digit counts. -/
@[expose] def port (k c : ℕ) : WindowArgs → Fin 3 := fun ⟨σ, i, δ, j⟩ =>
  let pi := read k c 2 (σ, i)
  let ni := read k c 0 (σ, i)
  let pj := read k c 2 (σ, j)
  let nj := read k c 0 (σ, j)
  ⟨(pi + nj + δ - (ni + pj)) % 3, Nat.mod_lt _ (by decide)⟩

/-- The streamed port agrees with the existing numeric port convention. -/
theorem val_port_eq_portOfNum (k c σ i δ j : ℕ) :
    (port k c ⟨σ, i, δ, j⟩).val = portOfNum k σ c i j δ := by
  simp only [port, read_eq_digitCount, portOfNum]

/-- The selected port is computed in native space linear in actual binary input storage. -/
theorem port_inSpace (k c : ℕ) :
    ComputableInSpaceWithOutput (port k c) encWindowArgs (encFinite (Fin 3))
      (fun a => (encWindowArgs a).length) := by
  have := read_inSpace k c 2
  have := read_inSpace k c 0
  exact (budget_finite (encC := encFinite (Fin 3)) id
    (budget_finMod (by decide : 0 < 3)
      (by space : ComputableInSpaceWithOutput (fun a : WindowArgs =>
      read k c 2 (a.schedule, a.target) + read k c 0 (a.schedule, a.candidate) + a.port -
        (read k c 0 (a.schedule, a.target) + read k c 2 (a.schedule, a.candidate)))
      encWindowArgs encNat fun a => (encWindowArgs a).length))).of_enc_eq fun ⟨_, _, _, _⟩ => rfl

/-- Locate the last earlier provider, returning its port or absence for a blank target block. -/
@[expose] def providerPort (k c : ℕ) (a : SearchArgs) : Option (Fin 3) :=
  (search k c a).map fun j => port k c ⟨a.schedule, a.target, a.port, j⟩

/-- Native optional provider ports include the predecessor search and use only actual binary
argument storage. A missing predecessor remains absent. -/
theorem providerPort_inSpace (k c : ℕ) :
    ComputableInSpaceWithOutput (providerPort k c) encSearchArgs
      (encSilentOption (encFinite (Fin 3)))
      (fun a => (encSearchArgs a).length) := by
  have := search_inSpace k c
  have := port_inSpace k c
  refine (by space : ComputableInSpaceWithOutput (fun a : SearchArgs =>
      if (search k c a).isSome then
        some (port k c ⟨a.schedule, a.target, a.port, (search k c a).getD 0⟩)
      else none) encSearchArgs (encSilentOption (encFinite (Fin 3)))
      (fun a => (encSearchArgs a).length)).of_enc_eq ?_
  rintro ⟨σ, i, δ⟩
  cases ht : search k c ⟨σ, i, δ⟩ <;> simp [providerPort, ht]

/-- The native optional port is exactly the one supplied to the functional entering-window
assembler by the same numbered schedule. -/
theorem providerPort_eq_portMap {k q : ℕ} (σ : ℕ) (i : Fin q) (h : Fin k) (δ : Fin 3) :
    providerPort k (h + 1) ⟨σ, i, δ⟩ =
      QueryReplay.Providers.portMap (scheduleOfNat k q σ) i h δ := by
  rw [providerPort, search_eq_lastBefore]
  unfold QueryReplay.Providers.portMap
  cases hl : lastBefore (InWindow (scheduleOfNat k q σ) h
      (portBlock (scheduleOfNat k q σ) i h δ)) i with
  | none => simp
  | some j =>
    simp only [Option.map_some]
    congr 1
    apply Fin.ext
    rw [val_port_eq_portOfNum, val_portOf]

/-- Compute every fixed work-head/neighbor port from the actual binary schedule and interval. -/
@[expose] def providerMap (k : ℕ) (a : ℕ × ℕ) : QueryReplay.Providers.PortMap k :=
  let (σ, i) := a
  fun h δ => providerPort k (h + 1) ⟨σ, i, δ⟩

/-- All provider ports can be computed natively; their fixed family size depends only on the
simulated machine's number of work tapes. -/
theorem providerMap_inSpace (k : ℕ) :
    ComputableInSpaceWithOutput (providerMap k)
      (encProd encNat encNat) QueryReplay.Providers.encPortMap
      (fun a => (encProd encNat encNat a).length) :=
  pi_linear fun h => pi_linear fun _ => by
    have := providerPort_inSpace k (h + 1)
    space [providerMap]

/-- The complete native provider map is the existing functional assembler's map. -/
theorem providerMap_eq_portMap {k q : ℕ} (σ : ℕ) (i : Fin q) :
    providerMap k (σ, i) = QueryReplay.Providers.portMap (scheduleOfNat k q σ) i := by
  funext h δ
  exact providerPort_eq_portMap σ i h δ

end Turing.MultiTapePTM.BlockComputation.ScheduleRead
