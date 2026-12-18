/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleReadSearch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleReadWindow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Native space for streamed predecessor search

The search retains its binary schedule and target, one binary cursor and the latest matching
interval. Each membership test reuses the streamed digit-count reader. Thus even a very large
binary target does not allocate an interval list or a power with runtime exponent.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.ScheduleRead

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

/-- Binary encoding of `(schedule, (target, port))` as framed binary naturals (`encNat`). -/
enc_structure encSearchArgs : SearchArgs where
  schedule : encNat, target : encNat, port : encNat

/-- Binary encoding of `(args, (cursor, latest))`: search arguments (`encSearchArgs`), binary
cursor (`encNat`), and silent-optional last matching interval (`encSilentOption encNat`). -/
enc_structure encSearchState : SearchState where
  args : encSearchArgs, cursor : encNat, latest : (encSilentOption encNat)

/-- A search step uses native space linear in its actual encoded state. -/
theorem searchStep_inSpace (k c : ℕ) :
    ComputableInSpaceWithOutput (searchStep k c) encSearchState encSearchState
      (fun a => (encSearchState a).length) := by
  have := inWindow_inSpace k c
  space [searchStep]

/-- A predecessor search stores only binary counters and the latest witness, with native
space linear in the actual schedule/target/port encoding. -/
theorem search_inSpace (k c : ℕ) :
    ComputableInSpaceWithOutput (search k c) encSearchArgs (encSilentOption encNat)
      (fun a => (encSearchArgs a).length) := by
  have hinit :
    ComputableInSpaceWithOutput (fun a : SearchArgs => SearchState.mk a 0 none) encSearchArgs
      encSearchState (fun a => (encSearchArgs a).length) := by space
  have hstates (a : SearchArgs) (j : ℕ) (hj : j ≤ a.target) :
      (encSearchState ((searchStep k c)^[j] ⟨a, 0, none⟩)).length ≤
        8 * (encSearchArgs a).length + 8 := by
    rcases a with ⟨σ, i, δ⟩
    dsimp only at hj
    have hcursor := searchIterate_cursor k c ⟨σ, i, δ⟩ j
    have hcontext := searchIterate_context k c ⟨σ, i, δ⟩ j
    have hc : (encNat j).length ≤ (encNat i).length := length_encNat_mono hj
    have hlatest :
        (encSilentOption encNat ((searchStep k c)^[j] ⟨⟨σ, i, δ⟩, 0, none⟩).latest).length ≤
          (encNat i).length + 1 := by
      cases hl : ((searchStep k c)^[j] ⟨⟨σ, i, δ⟩, 0, none⟩).latest with
      | none => simp
      | some v =>
        have hv := searchIterate_latest_bound k c ⟨σ, i, δ⟩ j v hl
        have hb := length_encNat_mono (hv.le.trans hj)
        simpa only [encSilentOption_some, List.length_cons] using Nat.add_le_add_right hb 1
    enc_len [encSearchState_apply, encSearchStateFields, encSearchArgs_apply,
      encSearchArgsFields, hcontext, hcursor]
  have hrun := budget_iterate (n := SearchArgs.target) (by space) hinit (searchStep_inSpace k c)
    hstates (.of_le_linear 8 8 fun _ => le_rfl)
  exact (encSearchState_latest_budget hrun).of_enc_eq fun _ => rfl

end Turing.MultiTapePTM.BlockComputation.ScheduleRead
