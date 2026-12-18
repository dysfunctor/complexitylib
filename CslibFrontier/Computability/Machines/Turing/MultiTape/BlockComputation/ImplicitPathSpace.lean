/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ImplicitPathCorrect
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleReadSearchSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Data.List.FinRange

/-!
# Native implicit block-tree navigation

Every provider branch is compiled for a fixed simulated work head. A fixed finite list of
provider searches is assembled and indexed by the runtime child number. Thus no head exponent
depends on runtime data. Following a path retains only its binary interval cursor and schedule.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.ImplicitPath

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

private theorem fixedList {α β ι : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (items : List ι) (f : ι → α → β)
    (hf : ∀ i, ComputableInSpaceWithOutput (f i) encA encB (fun a => (encA a).length)) :
    ComputableInSpaceWithOutput (fun a => items.map (fun i => f i a)) encA (encList encB)
      (fun a => (encA a).length) := by
  induction items with
  | nil => exact budget_const []
  | cons i items ih => exact budget_cons (hf i) ih

/-- Binary schedule and current source interval. -/
@[expose] noncomputable def encProviderArgs : (ℕ × ℕ) ↪ List Bool := encProd encNat encNat

/-- Binary encoding of `(schedule, (horizon, (index, child)))` as framed binary naturals
(`encNat`). -/
enc_structure encChildArgs : Args where
  schedule : encNat, horizon : encNat, index : encNat, child : encNat

/-- Binary encoding of `(schedule, (horizon, path))`: framed binary schedule (`encNat`),
framed binary horizon (`encNat`), and stored child-number path (`encList encNat`). -/
enc_structure encWalkArgs : WalkArgs where
  schedule : encNat, horizon : encNat, path : (encList encNat)

/-- One fixed work-head provider is computed in native linear space. -/
theorem provider_inSpace (k : ℕ) (p : Fin (k * 3)) :
    ComputableInSpaceWithOutput (fun a => provider k a p) encProviderArgs encNat
      (fun a => (encProviderArgs a).length) := by
  let hd := finProdFinEquiv.symm p
  have := ScheduleRead.search_inSpace k (hd.1.val + 1)
  have := ScheduleRead.encSearchArgs_mk_budget
    (fst encNat encNat) (snd encNat encNat) (budget_const (encB := encNat) hd.2.val)
  refine (by space : ComputableInSpaceWithOutput (fun a : ℕ × ℕ =>
      if (ScheduleRead.search k (hd.1.val + 1) ⟨a.1, a.2, hd.2.val⟩).isSome then
        (ScheduleRead.search k (hd.1.val + 1) ⟨a.1, a.2, hd.2.val⟩).getD 0 + 1
      else 0) encProviderArgs encNat (fun a => (encProviderArgs a).length)).of_enc_eq ?_
  rintro ⟨σ, n⟩
  change encNat (((ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩).map
    fun j => j + 1).getD 0) = encNat (if
      (ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩).isSome then
        (ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩).getD 0 + 1 else 0)
  cases ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩ <;> simp

/-- The provider family is fixed by the simulated machine, not by the runtime horizon. -/
theorem providers_inSpace (k : ℕ) :
    ComputableInSpaceWithOutput (providers k) encProviderArgs (encList encNat)
      (fun a => (encProviderArgs a).length) := by
  have h := fixedList encProviderArgs encNat (List.finRange (k * 3))
    (fun p a => provider k a p) (provider_inSpace k)
  exact h.of_enc_eq fun _ => by simp only [providers, List.ofFn_eq_map]

/-- Child navigation uses only binary comparisons and the fixed provider family. -/
theorem child_inSpace (k : ℕ) :
    ComputableInSpaceWithOutput (child k) encChildArgs encNat (fun a => (encChildArgs a).length) :=
      by
  have := providers_inSpace k
  refine (by space : ComputableInSpaceWithOutput (fun a : Args =>
      if a.index = 0 then 0
      else if decide (a.index - 1 < a.horizon) && decide (a.child < k * 3 + 1) then
        if a.child = 0 then a.index - 1
        else (providers k (a.schedule, a.index - 1)).getD (a.child - 1) 0
      else 0) encChildArgs encNat (fun a => (encChildArgs a).length)).of_enc_eq ?_
  rintro ⟨σ, q, n, j⟩
  cases n with
  | zero => simp [child]
  | succ n =>
    by_cases hn : n < q <;> by_cases hj : j < k * 3 + 1 <;>
      simp [child, hn, hj]

private theorem pathStep_inSpace (k : ℕ) :
    ComputableInSpaceWithOutput (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
      child k ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩)
      (encProd (encProd encProviderArgs encNat) encNat) encNat
      (fun p => (encProd (encProd encProviderArgs encNat) encNat p).length) := by
  have := child_inSpace k
  space

/-- Walking a stored path keeps only its decreasing binary interval cursor and fixed metadata. -/
theorem walk_inSpace (k : ℕ) :
    ComputableInSpaceWithOutput (walk k) encWalkArgs encNat (fun a => (encWalkArgs a).length) := by
  have hstates (a : WalkArgs) (i : ℕ) (_hi : i ≤ a.path.length) :
      (encNat ((a.path.take i).foldl (fun n j => child k ⟨a.schedule, a.horizon, n, j⟩)
        a.horizon)).length ≤ (encNat a.horizon).length :=
    length_encNat_mono (walk_le k a.schedule a.horizon (a.path.take i))
  have hspace (a : WalkArgs) (i : ℕ) (hi : i < a.path.length) :
      (encProd (encProd encProviderArgs encNat) encNat
        (((a.schedule, a.horizon), (a.path.take i).foldl
          (fun n j => child k ⟨a.schedule, a.horizon, n, j⟩) a.horizon), a.path[i])).length ≤
            16 * ((encWalkArgs a).length + 1) := by
    have hc := hstates a i hi.le
    have hm := length_le_encList_of_mem encNat (List.getElem_mem hi)
    enc_len [encWalkArgs_apply, encWalkArgsFields, encProviderArgs] at *
  have hfold := ComputableInSpaceWithOutput.foldlWith
    (encIn := encWalkArgs) (encP := encProviderArgs) (encB := encNat)
    (encA := encNat) (encL := encList encNat)
    (par := fun a : WalkArgs => (a.schedule, a.horizon))
    (list := fun a : WalkArgs => a.path) (init := fun a : WalkArgs => a.horizon)
    (Sp := fun a => (encWalkArgs a).length) (Sl := fun a => (encWalkArgs a).length)
    (Si := fun a => (encWalkArgs a).length)
    (Q := fun a => 16 * ((encWalkArgs a).length + 1))
    (B := fun a => (encNat a.horizon).length)
    (step := fun par n j => child k ⟨par.1, par.2, n, j⟩)
    (by space) (by space) (by space) (pathStep_inSpace k)
    hspace hstates
  exact (hfold.weaken (.of_le_linear 100 100 fun a => by
    enc_len [encWalkArgs_apply, encWalkArgsFields, encProviderArgs])).of_enc_eq fun _ => rfl

end Turing.MultiTapePTM.BlockComputation.ImplicitPath
