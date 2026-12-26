/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
import CslibFrontier.Computability.DecisionTree.Fourier
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# Complete read-once decision trees

In a complete tree with globally distinct queries and opposite sibling leaves, every
nontrivial subtree is balanced. A query at the last level is pivotal whenever it is
reached. At earlier levels it is pivotal half the time conditional on being reached.

## Main definitions

* `Cslib.DecisionTree.IsCompleteReadOnce` describes the trees in Exercise 3.25.
* `Cslib.DecisionTree.queryLevel` gives the zero-based level of a queried coordinate.

## Main results

* `Cslib.DecisionTree.IsCompleteReadOnce.influence_eq` computes each queried influence.
* `Cslib.DecisionTree.IsCompleteReadOnce.totalInfluence_eq` sums over all coordinates.
* `Cslib.DecisionTree.exists_degree_le_card_relevant_eq` realizes the junta lower bound.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercises 3.24 and 3.25.
-/

public section

namespace Cslib.DecisionTree

open Finset Function BitString
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-- A complete tree of depth `k` with globally distinct queries and opposite labels at
each pair of sibling leaves [O'Donnell, Exercise 3.25][ODonnell2014]. -/
inductive IsCompleteReadOnce : ℕ → DecisionTree ι Bool → Prop
  | leaf (b : Bool) : IsCompleteReadOnce 0 (.leaf b)
  | last (i : ι) (b : Bool) : IsCompleteReadOnce 1 (.node i (.leaf b) (.leaf !b))
  | branch {k : ℕ} {i : ι} {l r : DecisionTree ι Bool}
      (hl : IsCompleteReadOnce (k + 1) l) (hr : IsCompleteReadOnce (k + 1) r)
      (hi : i ∉ l.allQueries ∪ r.allQueries) (hd : Disjoint l.allQueries r.allQueries) :
      IsCompleteReadOnce (k + 2) (.node i l r)

/-- The level of a query, counting from zero. For repeated queries this follows
the first occurrence in preorder. Only used on members of `t.allQueries`. -/
@[expose] def queryLevel {β : Type*} (j : ι) : DecisionTree ι β → ℕ
  | .leaf _ => 0
  | .node i l r => if j = i then 0 else
      (if j ∈ l.allQueries then l.queryLevel j else r.queryLevel j) + 1

variable {t l r : DecisionTree ι Bool} {i j : ι} {k : ℕ}

theorem IsCompleteReadOnce.depth_eq (h : t.IsCompleteReadOnce k) : t.depth = k := by
  induction h with
  | leaf | last => rfl
  | branch _ _ _ _ ihl ihr => simp [ihl, ihr]

private theorem eval_update_of_notMem_allQueries {β : Type*} {t : DecisionTree ι β}
    (hi : i ∉ t.allQueries) (x : ι → Bool) (b : Bool) :
    t.eval (update x i b) = t.eval x :=
  t.eval_eq_of_forall_mem_queries fun j hj =>
    update_of_ne (fun (e : j = i) => hi (e ▸ t.queries_subset_allQueries x hj)) _ _

variable [Fintype ι]

/-- A coordinate outside the tree has zero influence for any real scoring of its leaves. -/
theorem influence_eq_zero_of_notMem_allQueries {β : Type*} {t : DecisionTree ι β}
    {g : β → ℝ} (hi : i ∉ t.allQueries) :
    influence i (fun x => g (t.eval x)) = 0 := by
  simp [influence, derivative, eval_update_of_notMem_allQueries hi]

/-- On disjoint coordinates any other tree disagrees with a positive-depth complete
read-once tree with probability one half. -/
theorem IsCompleteReadOnce.expect_ne (h : t.IsCompleteReadOnce k) (hk : k ≠ 0)
    (u : DecisionTree ι Bool) (hd : Disjoint t.allQueries u.allQueries) :
    (𝔼 x, if t.eval x = u.eval x then (0 : ℝ) else 1) = 1 / 2 := by
  induction h with
  | leaf => contradiction
  | last i b =>
    have hu : i ∉ u.allQueries := disjoint_left.mp hd (by simp [allQueries])
    rw [← Fintype.expect_expect_update _ i]
    simp only [Fintype.expect_bool, eval_node, update_self, Bool.cond_true, Bool.cond_false,
      eval_leaf, eval_update_of_notMem_allQueries hu]
    have he (a : Bool) : ((if b = a then (0 : ℝ) else 1) +
        (if (!b) = a then 0 else 1)) / 2 = 1 / 2 := by
      cases b <;> cases a <;> norm_num
    simp only [he, Fintype.expect_const]
  | @branch k i l r hl hr hi _ ihl ihr =>
    rw [allQueries, disjoint_insert_left, disjoint_union_left] at hd
    obtain ⟨hu, hdl, hdr⟩ := hd
    rw [mem_union, not_or] at hi
    rw [← Fintype.expect_expect_update _ i]
    simp only [Fintype.expect_bool, eval_node, update_self, Bool.cond_true, Bool.cond_false,
      eval_update_of_notMem_allQueries hi.1, eval_update_of_notMem_allQueries hi.2,
      eval_update_of_notMem_allQueries hu, ← expect_div, expect_add_distrib,
      ihl (by omega) hdl, ihr (by omega) hdr]
    norm_num

private theorem influence_node_of_ne (hi : i ∉ l.allQueries ∪ r.allQueries) (hj : j ≠ i) :
    influence j (fun x => signVal ((node i l r).eval x)) =
      (influence j (fun x => signVal (l.eval x)) + influence j (fun x => signVal (r.eval x))) /
        2 := by
  rw [mem_union, not_or] at hi
  simp only [influence_signVal]
  rw [← Fintype.expect_expect_update _ i, ← expect_add_distrib, expect_div]
  refine expect_congr rfl fun x _ => ?_
  simp only [Fintype.expect_bool, eval_node, update_of_ne hj,
    update_self, Bool.cond_true, Bool.cond_false, update_comm hj.symm,
    eval_update_of_notMem_allQueries hi.1, eval_update_of_notMem_allQueries hi.2]

private theorem influence_node_root (hi : i ∉ l.allQueries ∪ r.allQueries) :
    influence i (fun x => signVal ((node i l r).eval x)) =
      𝔼 x, if l.eval x = r.eval x then 0 else 1 := by
  rw [mem_union, not_or] at hi
  rw [influence_signVal]
  refine expect_congr rfl fun x _ => ?_
  simp only [eval_node, update_self, eval_update_of_notMem_allQueries hi.1,
    eval_update_of_notMem_allQueries hi.2]
  cases x i <;> simp [eq_comm]

private theorem influence_last (i : ι) (b : Bool) :
    influence i (fun x => signVal ((node i (leaf b) (leaf !b)).eval x)) = 1 := by
  rw [influence_node_root (by simp [allQueries])]
  cases b <;> simp

/-- **Influence at a query** [O'Donnell, Exercise 3.25][ODonnell2014]. A variable
at level `d` has influence `1 / 2^d` on the last level and `1 / 2^(d+1)` otherwise.
Variables outside the tree have zero influence by `influence_eq_zero_of_notMem_allQueries`. -/
theorem IsCompleteReadOnce.influence_eq (h : t.IsCompleteReadOnce k) (hj : j ∈ t.allQueries) :
    influence j (fun x => signVal (t.eval x)) =
      (if t.queryLevel j + 1 = k then 1 else 1 / 2) / 2 ^ t.queryLevel j := by
  induction h with
  | leaf => simp [allQueries] at hj
  | last i b =>
    simp only [allQueries, union_empty, mem_insert, notMem_empty, or_false] at hj
    subst j
    rw [influence_last]
    simp [queryLevel]
  | @branch k i l r hl hr hi hd ihl ihr =>
    rw [allQueries, mem_insert, mem_union] at hj
    rcases hj with rfl | hj
    · rw [influence_node_root hi, hl.expect_ne (by omega) r hd]
      simp [queryLevel]
    have hji : j ≠ i := fun e => hi (e ▸ mem_union.mpr hj)
    rw [influence_node_of_ne hi hji, queryLevel, ite_eq_right hji]
    rcases hj with h | h
    · rw [influence_eq_zero_of_notMem_allQueries (disjoint_left.mp hd h), ihl h, add_zero,
        ite_eq_left h, pow_succ, ← div_div]
      simp
    · have hn := disjoint_right.mp hd h
      rw [influence_eq_zero_of_notMem_allQueries hn, ihr h, zero_add, ite_eq_right hn,
        pow_succ, ← div_div]
      simp

private theorem totalInfluence_node (hi : i ∉ l.allQueries ∪ r.allQueries) :
    totalInfluence (fun x => signVal ((node i l r).eval x)) =
      influence i (fun x => signVal ((node i l r).eval x)) +
      (totalInfluence (fun x => signVal (l.eval x)) +
        totalInfluence (fun x => signVal (r.eval x))) / 2 := by
  simp only [totalInfluence, ← sum_add_distrib, sum_div]
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j =>
    (influence j (fun x => signVal (l.eval x)) +
      influence j (fun x => signVal (r.eval x))) / 2) (mem_univ i)]
  have h := not_or.mp (mt mem_union.mpr hi)
  rw [influence_eq_zero_of_notMem_allQueries h.1, influence_eq_zero_of_notMem_allQueries h.2,
    add_zero, zero_div, add_zero, add_comm]
  exact congrArg _ (sum_congr rfl fun _ hj => influence_node_of_ne hi (mem_erase.mp hj).1)

/-- **Total influence** [O'Donnell, Exercise 3.25][ODonnell2014]. At positive depth `k`
the last level contributes one and each of the preceding levels contributes one half. -/
theorem IsCompleteReadOnce.totalInfluence_eq (h : t.IsCompleteReadOnce k) :
    totalInfluence (fun x => signVal (t.eval x)) = if k = 0 then 0 else (k + 1 : ℝ) / 2 := by
  induction h with
  | leaf => simp [totalInfluence, influence_signVal]
  | last i b =>
    rw [totalInfluence_node (by simp [allQueries]), influence_last]
    have he (a : Bool) :
        totalInfluence (fun x : ι → Bool => signVal ((DecisionTree.leaf a).eval x)) = 0 := by
      simp [totalInfluence, influence_signVal]
    rw [he, he]
    norm_num
  | branch hl _ hi hd ihl ihr =>
    rw [totalInfluence_node hi, influence_node_root hi, hl.expect_ne (by omega) _ hd, ihl, ihr]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring

omit [Fintype ι] in
/-- Build a complete read-once tree on any prescribed set of `2 ^ k - 1` coordinates. -/
theorem exists_isCompleteReadOnce (k : ℕ) (s : Finset ι) (hs : #s + 1 = 2 ^ k) :
    ∃ t : DecisionTree ι Bool, t.IsCompleteReadOnce k ∧ t.allQueries = s := by
  induction k generalizing s with
  | zero =>
    have he : #s = 0 := by simpa using hs
    exact ⟨leaf false, .leaf false, (card_eq_zero.mp he).symm⟩
  | succ k ih =>
    have hn : 0 < 2 ^ k := by positivity
    rw [pow_succ] at hs
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < #s by omega)
    cases k with
    | zero =>
      obtain ⟨j, rfl⟩ := card_eq_one.mp (show #s = 1 by omega)
      exact ⟨node j (leaf false) (leaf true), .last j false, by simp [allQueries]⟩
    | succ k =>
      have he := card_erase_of_mem hi
      obtain ⟨p, hp, hpc⟩ := exists_subset_card_eq (s := s.erase i)
        (n := 2 ^ (k + 1) - 1) (by omega)
      obtain ⟨l, hl, hlp⟩ := ih p (by omega)
      obtain ⟨r, hr, hrp⟩ := ih (s.erase i \ p) (by rw [card_sdiff_of_subset hp]; omega)
      refine ⟨node i l r, .branch hl hr ?_ ?_, ?_⟩
      · rw [hlp, hrp, union_sdiff_of_subset hp]
        exact notMem_erase _ _
      · rw [hlp, hrp]
        exact disjoint_sdiff_self_right
      · rw [allQueries, hlp, hrp, union_sdiff_of_subset hp, insert_erase hi]

/-- Every variable of a complete read-once tree is relevant, and only these are. -/
theorem IsCompleteReadOnce.filter_relevant_eq (h : t.IsCompleteReadOnce k) :
    (univ.filter fun i => ∃ x, t.eval (update x i !x i) ≠ t.eval x) = t.allQueries := by
  ext i
  rw [mem_filter, and_iff_right (mem_univ _), ← influence_signVal_ne_zero_iff]
  refine ⟨fun hi => by_contra fun hn => hi (influence_eq_zero_of_notMem_allQueries hn), ?_⟩
  intro hi
  rw [h.influence_eq hi]
  split <;> positivity

/-- **Lower bound on the junta size** [O'Donnell, Exercise 3.24][ODonnell2014]. For each
`k` a function of degree at most `k` can depend on all `2 ^ k - 1` input coordinates. -/
theorem exists_degree_le_card_relevant_eq (k : ℕ) :
    ∃ f : (Fin (2 ^ k - 1) → Bool) → Bool,
      (∀ S : Finset (Fin (2 ^ k - 1)), k < #S → fourierCoeff (fun x => signVal (f x)) S = 0) ∧
      #{i | ∃ x, f (update x i !x i) ≠ f x} = 2 ^ k - 1 := by
  obtain ⟨t, ht, hs⟩ := exists_isCompleteReadOnce k (univ : Finset (Fin (2 ^ k - 1))) (by
    rw [card_univ, Fintype.card_fin]
    exact Nat.sub_add_cancel (one_le_pow₀ (by decide)))
  refine ⟨t.eval, fun S hS => fourierCoeff_eq_zero_of_depth_lt signVal t ?_, ?_⟩
  · rwa [ht.depth_eq]
  · rw [ht.filter_relevant_eq, hs, card_univ, Fintype.card_fin]

end Cslib.DecisionTree
