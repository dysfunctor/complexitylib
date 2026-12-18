/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleReadSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleReadCorrect
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Space

/-!
# Streamed schedule window membership

Window membership is computed from four streamed digit counts. The schedule, target interval,
port and candidate predecessor are binary runtime data. No interval list or runtime power is
allocated; tape number and digit offset are fixed machine parameters.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.ScheduleRead

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

/-- Schedule, target interval, target port and candidate preceding interval. -/
structure WindowArgs where
  /-- Binary schedule number. -/
  schedule : ℕ
  /-- Target interval index. -/
  target : ℕ
  /-- Target port index. -/
  port : ℕ
  /-- Candidate preceding interval index. -/
  candidate : ℕ
  deriving @[expose] DecidableEq

/-- Binary encoding of `(schedule, (target, (port, candidate)))` as framed binary naturals
(`encNat`). -/
enc_structure encWindowArgs : WindowArgs where
  schedule : encNat, target : encNat, port : encNat, candidate : encNat

/-- Compare the positive/negative counts defining two windows, using streamed readers. -/
@[expose] def inWindow (k c : ℕ) : WindowArgs → Bool := fun ⟨σ, i, δ, j⟩ =>
  let pi := read k c 2 (σ, i)
  let ni := read k c 0 (σ, i)
  let pj := read k c 2 (σ, j)
  let nj := read k c 0 (σ, j)
  decide (pj + ni + 1 ≤ nj + pi + δ + 1 ∧ nj + pi + δ ≤ pj + ni + 2)

/-- The streamed comparison has exactly the existing numeric schedule semantics. -/
theorem inWindow_eq (k c σ i δ j : ℕ) :
    inWindow k c ⟨σ, i, δ, j⟩ = inWindowNum k σ c i δ j := by
  simp only [inWindow, read_eq_digitCount, inWindowNum]

/-- Native window membership uses space linear in actual binary input storage. -/
theorem inWindow_inSpace (k c : ℕ) :
    ComputableInSpaceWithOutput (inWindow k c) encWindowArgs encBool
      (fun a => (encWindowArgs a).length) := by
  have htarget :
    ComputableInSpaceWithOutput (fun a : WindowArgs => (a.schedule, a.target)) encWindowArgs
      (encProd encNat encNat) (fun a => (encWindowArgs a).length) := by space
  have hcand :
    ComputableInSpaceWithOutput (fun a : WindowArgs => (a.schedule, a.candidate)) encWindowArgs
      (encProd encNat encNat) (fun a => (encWindowArgs a).length) := by space
  have := budget_comp_linear (read_inSpace k c 2) htarget
  have := budget_comp_linear (read_inSpace k c 0) htarget
  have := budget_comp_linear (read_inSpace k c 2) hcand
  have := budget_comp_linear (read_inSpace k c 0) hcand
  have hmain : ComputableInSpaceWithOutput (fun a : WindowArgs =>
      let pi := read k c 2 (a.schedule, a.target)
      let ni := read k c 0 (a.schedule, a.target)
      let pj := read k c 2 (a.schedule, a.candidate)
      let nj := read k c 0 (a.schedule, a.candidate)
      decide (pj + ni + 1 ≤ nj + pi + a.port + 1 ∧ nj + pi + a.port ≤ pj + ni + 2))
      encWindowArgs encBool (fun a => (encWindowArgs a).length) := by
    space
  exact hmain.of_enc_eq fun ⟨_, _, _, _⟩ => rfl

end Turing.MultiTapePTM.BlockComputation.ScheduleRead
