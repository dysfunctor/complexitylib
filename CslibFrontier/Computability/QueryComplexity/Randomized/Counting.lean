/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Randomized
import CslibFrontier.Computability.DecisionTree.Leaves
import CslibFrontier.Probability.Minimax.Counting

/-!
# Counting lower bounds for randomized decision trees

A decision tree of depth `q` has at most `2 ^ q` leaves, so it takes at most `2 ^ q` values
(`Cslib.DecisionTree.card_le_two_pow_depth_of_injOn`). A randomized decision tree that recovers a
function `F`, injective on a finite set `S` of inputs, with error at most `ε` on every input of
`S`, therefore satisfies `|S| (1 - ε) ≤ 2 ^ q`
(`Cslib.RandomizedDecisionTree.card_mul_one_sub_le_two_pow_depth`): each tree it can draw is right
on at most `2 ^ q` inputs of `S`, while averaged over the trees it is right on at least
`|S| (1 - ε)` of them. This is the information-theoretic lower bound for search problems with
`|S|` distinct answers.

## Main results

* `Cslib.RandomizedDecisionTree.card_mul_one_sub_le_two_pow_depth`: `|S| (1 - ε) ≤ 2 ^ depth`.
-/

public section

namespace Cslib.RandomizedDecisionTree

open Finset

variable {ι β : Type*}

/-- **Counting lower bound for randomized recovery**: a randomized decision tree that recovers a
function `F`, injective on a finite set `S` of inputs, with error at most `ε` on every input of
`S`, has depth `q` with `|S| (1 - ε) ≤ 2 ^ q`. -/
theorem card_mul_one_sub_le_two_pow_depth (μ : RandomizedDecisionTree ι β)
    {F : (ι → Bool) → β} {S : Finset (ι → Bool)} (hF : Set.InjOn F S) {ε : ℝ}
    (hμ : ∀ x ∈ S, μ.errorProb F x ≤ ε) : (S.card : ℝ) * (1 - ε) ≤ 2 ^ μ.depth := by
  classical
  obtain ⟨t, ht, hcount⟩ := Probability.exists_mem_support_le_card_filter μ S
    (fun t x => t.eval x = F x) hμ
  refine hcount.trans ?_
  exact_mod_cast (t.card_le_two_pow_depth_of_injOn
    (S := S.filter fun x => t.eval x = F x) (hF.mono fun _ hx => (mem_filter.mp hx).1)
    fun _ hx => (mem_filter.mp hx).2).trans (Nat.pow_le_pow_right two_pos (depth_le_depth ht))

end Cslib.RandomizedDecisionTree
