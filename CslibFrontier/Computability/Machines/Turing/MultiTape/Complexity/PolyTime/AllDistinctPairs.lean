/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.List.AllDistinctPairs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Checking distinct pairs in polynomial time

A polynomial-time relation gives a polynomial-time scan of all distinct pairs of a computed list.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Check both orientations of every distinct pair, with a relation capturing the input. -/
@[fun_prop]
theorem allDistinctPairsWithInput {γ α : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {rel : γ → α → α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hrel : ComputableInPolyTime (fun p : (γ × α) × α => rel p.1.1 p.1.2 p.2)
      (encProd (encProd encIn encA) encA) encBool) :
    ComputableInPolyTime (fun x => (list x).allDistinctPairs (rel x)) encIn encBool := by
  unfold List.allDistinctPairs
  apply allWithInput hlist
  apply allWithInput (hlist.comp (fst _ _))
  exact bool_or.comp ((by fun_prop : ComputableInPolyTime _ _ encBool).prod hrel)

end Turing.MultiTapeTM.ComputableInPolyTime
