/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Set.Pairwise.Basic

/-!
# Checking all distinct pairs

`List.allDistinctPairs` checks a Boolean relation in both orientations on distinct list entries.
-/

public section

namespace List

/-- Test every ordered pair of unequal entries, allowing repeated list entries. -/
@[expose] def allDistinctPairs {α : Type*} [DecidableEq α]
    (l : List α) (rel : α → α → Bool) : Bool :=
  l.all fun a => l.all fun b => decide (a = b) || rel a b

/-- The scan checks the relation on every pair of distinct elements of the underlying set. -/
theorem allDistinctPairs_eq_true_iff {α : Type*} [DecidableEq α]
    (l : List α) (rel : α → α → Bool) :
    l.allDistinctPairs rel = true ↔ {a | a ∈ l}.Pairwise (fun a b => rel a b = true) := by
  simp only [allDistinctPairs, all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Set.Pairwise, Set.mem_ofPred_eq]
  exact ⟨fun h a ha b hb hab => (h a ha b hb).resolve_left hab,
    fun h a ha b hb => if hab : a = b then Or.inl hab else Or.inr (h ha hb hab)⟩

private example :
    [0, 1].allDistinctPairs (fun a b => decide (a < b)) = false ∧
    [1, 0].allDistinctPairs (fun a b => decide (a < b)) = false := by decide

private example : [1, 1].allDistinctPairs (fun _ _ => false) = true := by decide

end List
