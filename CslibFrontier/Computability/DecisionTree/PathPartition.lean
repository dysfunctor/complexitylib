/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.AffineScore
public import CslibFrontier.Computability.DecisionTree.Prune
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.SpectralNorm
import CslibFrontier.Foundations.BooleanAnalysis.Subcube
import Mathlib.Tactic.Positivity

/-!
# The partition into decision-tree paths

Choose one input for each reachable path. The inputs reaching that leaf form a subcube
defined by the bits queried on the representative. Unreachable leaves contribute nothing,
so repeated queries are allowed.

## Main results

* `Cslib.DecisionTree.exists_eval_eq_sum_subcube` decomposes an output into indicators.
* `Cslib.DecisionTree.card_filter_fourierCoeff_ne_zero_le` bounds real Fourier sparsity.
* `Cslib.DecisionTree.exists_le_abs_fourierCoeff_of_path` uses the value at a shallow leaf.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §§3.2 and 3.6.
-/

public section

namespace Cslib.DecisionTree

open Finset BitString
open scoped BigOperators

variable {ι β : Type*} [DecidableEq ι]

/-- The fiber of any reachable path is the subcube specified by its queried coordinates. -/
theorem path_eq_iff_forall_mem_queries (t : DecisionTree ι β) (x y : ι → Bool) :
    t.path y = t.path x ↔ ∀ i ∈ t.queries x, y i = x i := by
  refine ⟨?_, t.path_eq_of_forall_mem_queries⟩
  induction t with
  | leaf => simp
  | node i l r ihl ihr =>
    simp only [path, List.cons.injEq, queries_node, forall_mem_insert]
    rintro ⟨he, h⟩
    rw [he] at h
    refine ⟨he, ?_⟩
    cases hx : x i <;> rw [hx] at h
    · exact ihl h
    · exact ihr h

/-- When paths have no repeated queries, every structural leaf can be reached. -/
theorem QueriesDistinctFrom.exists_path_eq {A : Finset ι} {t : DecisionTree ι β}
    (h : t.QueriesDistinctFrom A) {p : List Bool} (hp : p ∈ t.paths) :
    ∃ x, t.path x = p := by
  induction t generalizing A p with
  | leaf =>
    rw [paths_leaf, List.mem_singleton] at hp
    exact ⟨fun _ => false, hp.symm⟩
  | node i l r ihl ihr =>
    rw [paths_node, List.mem_append, List.mem_map, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨x, hx⟩ := ihl h.2.1 hq
      exact ⟨Function.update x i false, by
        simp [path, h.2.1.path_update_of_mem (mem_insert_self i A), hx]⟩
    · obtain ⟨x, hx⟩ := ihr h.2.2 hq
      exact ⟨Function.update x i true, by
        simp [path, h.2.2.path_update_of_mem (mem_insert_self i A), hx]⟩

variable [Fintype ι]

/-- There are at most as many reachable paths as structural leaves. -/
theorem card_image_path_le_leafCount (t : DecisionTree ι β) :
    #(univ.image t.path) ≤ t.leafCount := by
  rw [← length_paths, ← List.toFinset_card_of_nodup t.nodup_paths]
  exact card_le_card (image_subset_iff.mpr fun x _ => List.mem_toFinset.mpr (t.path_mem_paths x))

/-- **Path decomposition** [O'Donnell, Fact 3.15][ODonnell2014]. Choose representatives
`r p` for the reachable paths `p`. The subcube indicator for `p` tests agreement with `r p`
at every coordinate queried on its path. -/
theorem exists_eval_eq_sum_subcube (t : DecisionTree ι β) :
    ∃ r : ↥(univ.image t.path) → (ι → Bool), (∀ p, t.path (r p) = p.val) ∧
      ∀ (g : β → ℝ) (x : ι → Bool), g (t.eval x) =
        ∑ p, g (t.eval (r p)) *
          if ∀ i ∈ t.queries (r p), x i = r p i then (1 : ℝ) else 0 := by
  have h (p : ↥(univ.image t.path)) : ∃ y, t.path y = p.val := by
    obtain ⟨y, -, hy⟩ := mem_image.mp p.property
    exact ⟨y, hy⟩
  choose r hr using h
  refine ⟨r, hr, fun g x => ?_⟩
  let p : ↥(univ.image t.path) := ⟨t.path x, mem_image_of_mem _ (mem_univ _)⟩
  have he (q : ↥(univ.image t.path)) : (∀ i ∈ t.queries (r q), x i = r q i) ↔ p = q := by
    rw [← path_eq_iff_forall_mem_queries, hr, Subtype.ext_iff]
  simp only [he, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  exact congrArg g (t.eval_eq_of_path_eq (hr p).symm)

/-- **Fourier sparsity of real decision trees** [O'Donnell, Proposition 3.16][ODonnell2014].
Each leaf contributes only subsets of its queried coordinates. -/
theorem card_filter_fourierCoeff_ne_zero_le (g : β → ℝ) (t : DecisionTree ι β) :
    #{S | fourierCoeff (fun x => g (t.eval x)) S ≠ 0} ≤ t.leafCount * 2 ^ t.depth := by
  obtain ⟨r, -, hr⟩ := t.exists_eval_eq_sum_subcube
  let D (p : ↥(univ.image t.path)) := (t.queries (r p)).powerset
  have hsub :
      (univ.filter fun S => fourierCoeff (fun x => g (t.eval x)) S ≠ 0) ⊆ univ.biUnion D := by
    intro S hS
    rw [mem_filter, funext (hr g), fourierCoeff_sum_mul] at hS
    obtain ⟨p, hp, hne⟩ := exists_ne_zero_of_sum_ne_zero hS.2
    refine mem_biUnion.mpr ⟨p, hp, mem_powerset.mpr ?_⟩
    by_contra h
    exact hne (by rw [fourierCoeff_ite_forall_mem_eq, ite_eq_right h, mul_zero])
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ p, #(D p) ≤ ∑ _p : ↥(univ.image t.path), 2 ^ t.depth :=
        sum_le_sum fun p _ => by
          simp only [D, card_powerset]
          exact Nat.pow_le_pow_right (by decide) (t.card_queries_le_depth _)
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
      exact Nat.mul_le_mul_right _ t.card_image_path_le_leafCount

/-- **Spectral norm bound** [O'Donnell, Proposition 3.16][ODonnell2014]. Only attained
outputs need be bounded. Each reachable path contributes at most `B`. -/
theorem sum_abs_fourierCoeff_le_mul_leafCount (g : β → ℝ) (t : DecisionTree ι β)
    {B : ℝ} (h : ∀ x, |g (t.eval x)| ≤ B) :
    ∑ S, |fourierCoeff (fun x => g (t.eval x)) S| ≤ B * t.leafCount := by
  obtain ⟨r, -, hr⟩ := t.exists_eval_eq_sum_subcube
  rw [funext (hr g)]
  refine (sum_abs_fourierCoeff_sum_mul_le (fun p => g (t.eval (r p)))
    (fun p x => if ∀ i ∈ t.queries (r p), x i = r p i then 1 else 0)).trans ?_
  calc
    _ ≤ ∑ _p : ↥(univ.image t.path), B := by
      refine sum_le_sum fun p _ => ?_
      simp only [fourierCoeff_ite_forall_mem_eq, apply_ite abs, abs_zero, abs_div,
        abs_chi, abs_pow, abs_two]
      rw [← sum_filter, filter_subset_univ, sum_const, card_powerset, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, mul_one_div_cancel (by positivity), mul_one]
      exact h _
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast t.card_image_path_le_leafCount)
        ((abs_nonneg _).trans (h fun _ => false))

/-- **Shallow leaf bound** [O'Donnell, Exercise 3.30][ODonnell2014]. A path of length
`t.cost x` to a leaf of value `b` witnesses a Fourier coefficient of magnitude at least
`|b| / 2 ^ (t.cost x)`, supported on the coordinates queried along that path. -/
theorem exists_le_abs_fourierCoeff_of_path (g : β → ℝ) (t : DecisionTree ι β) (x : ι → Bool) :
    ∃ S ⊆ t.queries x, |g (t.eval x)| / 2 ^ t.cost x ≤
      |fourierCoeff (fun y => g (t.eval y)) S| := by
  let J := t.queries x
  let f := fun y => g (t.eval y)
  have he (z : ι → Bool) : f (J.piecewise x z) = f x := by
    exact congrArg g (t.eval_eq_of_forall_mem_queries fun i hi => piecewise_eq_of_mem _ _ _ hi)
  have hs := expect_piecewise_eq_sum f J x
  simp only [he, Fintype.expect_const, filter_subset_univ] at hs
  obtain ⟨S, hS, hmax⟩ := J.powerset.exists_max_image (fun T => |fourierCoeff f T|)
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  refine ⟨S, mem_powerset.mp hS, (div_le_iff₀ (by positivity)).mpr ?_⟩
  calc
    |f x| ≤ ∑ T ∈ J.powerset, |fourierCoeff f T| := by
      rw [hs]
      exact abs_sum_mul_chi_le J.powerset (fourierCoeff f) x
    _ ≤ ∑ _T ∈ J.powerset, |fourierCoeff f S| := sum_le_sum hmax
    _ ≤ _ := by
      rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (t.card_queries_le_cost x)) (abs_nonneg _)

end Cslib.DecisionTree
