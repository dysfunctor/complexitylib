/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Spectrum
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-step cut-walk bounds and one-sided spectral edge expansion on rotation maps

For a regular multigraph `G : Cslib.RotationMap V D` of degree `d = |D|` on `n = |V|` vertices
(with parallel edges and self-loops allowed), the one-sided 1-step expander mixing bound
`Cslib.RotationMap.le_card_interedges_compl_of_expect_mul_walk_le` gives
`(1 - λ₂(G)) d |S| |Sᶜ| ≤ n #(G.interedges S Sᶜ)`. When `λ₂(G)` is close to `1`—in particular on
small-degree regular and bipartite Ramanujan graphs where `-1` is an eigenvalue of `G.walk`—higher
powers of `G.walk` yield strictly sharper one-sided edge-expansion bounds because the polynomial
lower bounds remain nonnegative across `[-1, λ₂(G)]`. All multi-step cut-walk inequalities and
sum-of-squares spectral bounds below are original to this formalization:

1. **Combinatorial 2-step and 3-step cut-walk upper bounds
   (`walk_two_le_mul_card_interedges`, `walk_three_le_mul_card_interedges`):**
   Counting `k`-step dart walks from `S` to `Sᶜ` in terms of `#(G.interedges S Sᶜ)`:
   * For `k = 2`, splitting at the middle vertex gives
     `d² n 𝔼 1_S · G.walk² 1_{Sᶜ} ≤ (2 d - 2) #(G.interedges S Sᶜ)`.
   * For `k = 3`, partitioning the middle dart across `S × S`, `Sᶜ × Sᶜ`, `S × Sᶜ`, and `Sᶜ × S`
     bounds the 3-step cut-walk count via the bilinear cut-degree form
     `d(d - a) + d(d - b) + (d - a)(d - b) + a b ≤ 3 d² - 4 d + 2` for `a, b ∈ [1, d]`, giving
     `d³ n 𝔼 1_S · G.walk³ 1_{Sᶜ} ≤ (3 d² - 4 d + 2) #(G.interedges S Sᶜ)`.
2. **One-sided 2-step and 3-step spectral bounds via `orthogonalWalk` and `secondEigenvalue`
   (`walk2_le_card_interedges_compl_of_secondEigenvalue_le`, `walk2_le_card_interedges_compl`,
   `walk3_le_card_interedges_compl_of_secondEigenvalue_le`, `walk3_le_card_interedges_compl`):**
   Expanding the centered cut vector in the orthonormal eigenbasis of `G.orthogonalWalk` on
   `orthogonalSubmodule V` (where every eigenvalue `ν` satisfies `-1 ≤ ν ≤ G.secondEigenvalue`
   without any `μ < 1` or `2 ≤ d` restriction):
   * **2-step bound:** From `(1 - ν²) + (1 - μ)(1 - ν) - 2(1 - μ) = (1 + ν)(μ - ν) ≥ 0` on
     `[-1, μ]`, any `μ ≥ λ₂(G)` satisfies
     `2 (1 - μ) d² |S| |Sᶜ| ≤ ((3 - μ) d - 2) n #(G.interedges S Sᶜ)`.
   * **3-step SOS bound:** From
     `(1 - ν³) - (3 / 4) μ² (1 - ν) - (1 - μ)(1 + μ / 2)² = (μ - ν)(ν + μ / 2)² ≥ 0` for all
     real `ν ≤ μ`, any `μ ≥ λ₂(G)` satisfies
     `(1 - μ) (1 + μ / 2)² d³ |S| |Sᶜ| ≤ ((3 - (3 / 4) μ²) d² - 4 d + 2) n #(G.interedges S Sᶜ)`.

## Dominance regimes vs. 1-step mixing

Let `lam = d μ` (`μ = λ₂(G) < 1`):

* **2-step vs. 1-step:** `walk2_le_card_interedges_compl` multiplies the 1-step bound
  `(d - lam) |S| |Sᶜ| / n` by `2 d / (3 d - 2 - lam)`, strictly improving 1-step iff
  `d - 2 < lam < d` (`1 - 2 / d < μ < 1`), matching 1-step at `lam = d - 2`, and **losing to
  1-step whenever `lam < d - 2`** (in particular on `d`-regular Ramanujan graphs `lam = 2 √(d - 1)`
  for all `d ≥ 7`, while winning for `2 ≤ d ≤ 6`).
* **3-step SOS vs. 1-step and 2-step:** As `μ → 1⁻` (`lam → d⁻`), the 3-step multiplier approaches
  `9 d² / (9 d² - 16 d + 8)`, which strictly beats both 1-step (`1`) and 2-step (`d / (d - 1)`) for
  every `d ≥ 2` (`9 d² (d - 1) - d (9 d² - 16 d + 8) = d (7 d - 8) > 0`). However, at the Ramanujan
  threshold `lam = 2 √(d - 1)`, 3-step beats 2-step and 1-step for `d ∈ {3, 4}`, loses to 2-step at
  `d = 5` (`49 / 180 < 5 / 18`), and is **strictly weaker than 1-step mixing for every `d ≥ 6`**
  (approaching `1 / 3` of the 1-step bound as `d → ∞`).

## Main results

* `Cslib.RotationMap.walk_two_le_mul_card_interedges`: combinatorial 2-step cut-walk upper bound.
* `Cslib.RotationMap.walk_three_le_mul_card_interedges`: combinatorial 3-step cut-walk upper bound.
* `Cslib.RotationMap.walk2_le_card_interedges_compl_of_secondEigenvalue_le`,
  `Cslib.RotationMap.walk2_le_card_interedges_compl`: one-sided 2-step spectral edge expansion.
* `Cslib.RotationMap.walk3_le_card_interedges_compl_of_secondEigenvalue_le`,
  `Cslib.RotationMap.walk3_le_card_interedges_compl`: one-sided 3-step SOS spectral edge expansion.

## References

* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
-/

public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators RealInnerProductSpace

variable {V D : Type*} [Fintype V] [Fintype D] (G : RotationMap V D)

section CutWalks

variable [DecidableEq V]

/-- Real `{0, 1}` indicator function of a vertex subset `S`. -/
private def indVec (S : Finset V) (v : V) : ℝ :=
  if v ∈ S then 1 else 0

omit [Fintype D] in
private theorem indVec_add_compl (S : Finset V) (v : V) : indVec S v + indVec Sᶜ v = 1 := by
  unfold indVec
  by_cases hv : v ∈ S <;>
    simp only [hv, mem_compl, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero, zero_add]

omit [Fintype V] [Fintype D] in
private theorem indVec_mul_self (S : Finset V) (v : V) : indVec S v * indVec S v = indVec S v := by
  unfold indVec; split_ifs <;> ring

omit [Fintype D] in
private theorem sum_indVec (S : Finset V) : ∑ v : V, indVec S v = (#S : ℝ) := by
  simp only [indVec, sum_boole, filter_mem_eq_inter, univ_inter]

/-- Number of darts out of `v` whose endpoint lies in `S`. -/
private def dartDeg (S : Finset V) (v : V) : ℝ :=
  (#(univ.filter fun i : D ↦ G.neighbor v i ∈ S) : ℝ)

omit [Fintype V] in
private theorem dartDeg_nonneg (S : Finset V) (v : V) : 0 ≤ G.dartDeg S v :=
  Nat.cast_nonneg _

omit [Fintype V] in
private theorem dartDeg_le_card (S : Finset V) (v : V) : G.dartDeg S v ≤ Fintype.card D :=
  Nat.cast_le.2 (card_filter_le _ _)

private theorem dartDeg_add_compl (S : Finset V) (v : V) :
    G.dartDeg S v + G.dartDeg Sᶜ v = Fintype.card D := by
  simp only [dartDeg, mem_compl]
  exact_mod_cast card_filter_add_card_filter_not fun i : D ↦ G.neighbor v i ∈ S

omit [Fintype V] in
private theorem card_mul_walk_indVec (S : Finset V) (v : V) :
    (Fintype.card D : ℝ) * G.walk (indVec S) v = G.dartDeg S v := by
  rw [walk_apply, Fintype.card_mul_expect]
  simp only [indVec, sum_boole, dartDeg]

omit [Fintype V] in
private theorem sum_interedges_eq_sum_filter (S T : Finset V) (h : V × D → ℝ) :
    ∑ e ∈ G.interedges S T, h e =
      ∑ x ∈ S, ∑ i ∈ univ.filter (fun i : D ↦ G.neighbor x i ∈ T), h (x, i) := by
  rw [interedges, sum_filter, sum_product]
  exact sum_congr rfl fun x _ ↦ (sum_filter _ _).symm

omit [Fintype V] in
private theorem sum_interedges_rot (S T : Finset V) (h : V × D → ℝ) :
    ∑ e ∈ G.interedges S T, h e = ∑ e ∈ G.interedges T S, h (G.rot e) := by
  refine sum_bij (fun e _ ↦ G.rot e) (fun e he ↦ ?_)
    (fun _ _ _ _ heq ↦ G.rot_involutive.injective heq)
    (fun e he ↦ ⟨G.rot e, ?_, G.rot_rot e⟩)
    (fun e _ ↦ by rw [G.rot_rot])
  · obtain ⟨hS, hT⟩ := mem_interedges.1 he
    exact mem_interedges.2 ⟨hT, by simpa only [neighbor, Prod.mk.eta, G.rot_rot] using hS⟩
  · obtain ⟨hT, hS⟩ := mem_interedges.1 he
    exact mem_interedges.2 ⟨hS, by simpa only [neighbor, Prod.mk.eta, G.rot_rot] using hT⟩

omit [Fintype V] in
private theorem sum_interedges_fst (S T : Finset V) (f : V → ℝ) :
    ∑ e ∈ G.interedges S T, f e.1 = ∑ x ∈ S, f x * G.dartDeg T x := by
  rw [G.sum_interedges_eq_sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [sum_const, nsmul_eq_mul, mul_comm]
  rfl

omit [Fintype V] in
private theorem sum_interedges_neighbor (S T : Finset V) (g : V → ℝ) :
    ∑ e ∈ G.interedges S T, g (G.neighbor e.1 e.2) = ∑ y ∈ T, g y * G.dartDeg S y := by
  rw [G.sum_interedges_rot]
  have h1 : ∑ e ∈ G.interedges T S, g (G.neighbor (G.rot e).1 (G.rot e).2) =
      ∑ e ∈ G.interedges T S, g e.1 :=
    sum_congr rfl fun e _ ↦ by simp only [neighbor, Prod.mk.eta, G.rot_rot]
  rw [h1, G.sum_interedges_fst]

omit [Fintype V] in
private theorem card_interedges_eq_sum_dartDeg (S T : Finset V) :
    (#(G.interedges S T) : ℝ) = ∑ x ∈ S, G.dartDeg T x := by
  simpa only [sum_const, nsmul_eq_mul, mul_one, one_mul] using
    G.sum_interedges_fst S T (fun _ ↦ (1 : ℝ))

omit [Fintype V] in
private theorem one_le_dartDeg_of_mem_interedges {S T : Finset V} {e : V × D}
    (he : e ∈ G.interedges S T) :
    1 ≤ G.dartDeg T e.1 ∧ 1 ≤ G.dartDeg S (G.neighbor e.1 e.2) := by
  rcases e with ⟨x, i⟩
  obtain ⟨hS, hT⟩ := mem_interedges.1 he
  refine ⟨Nat.one_le_cast.2 (card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hT⟩⟩),
    Nat.one_le_cast.2 (card_pos.2 ⟨(G.rot (x, i)).2, mem_filter.2 ⟨mem_univ _, ?_⟩⟩)⟩
  rwa [G.neighbor_neighbor_rot x i]

private theorem card_mul_expect_indVec_walk_indVec (S T : Finset V) :
    (Fintype.card D : ℝ) * (Fintype.card V : ℝ) *
        (𝔼 v, indVec S v * G.walk (indVec T) v) = (#(G.interedges S T) : ℝ) := by
  rw [mul_assoc, Fintype.card_mul_expect, mul_sum, card_interedges_eq_sum_dartDeg G]
  have hterm : ∀ v : V, (Fintype.card D : ℝ) * (indVec S v * G.walk (indVec T) v) =
      if v ∈ S then G.dartDeg T v else 0 := fun v ↦ by
    by_cases hv : v ∈ S
    · simp only [indVec, hv, ↓reduceIte, one_mul]
      exact card_mul_walk_indVec G T v
    · simp only [indVec, hv, ↓reduceIte, zero_mul, mul_zero]
  simp_rw [hterm]
  rw [sum_ite_mem, univ_inter]

/-- **Combinatorial 2-step cut-walk upper bound:** for any regular multigraph
`G : RotationMap V D` of degree `d = |D|` on `n = |V|` vertices (self-loops and parallel edges
allowed) and any `S : Finset V`, the 2-step dart-walk count from `S` to `Sᶜ` is at most
`(2 d - 2) #(G.interedges S Sᶜ)`. -/
theorem walk_two_le_mul_card_interedges (S : Finset V) :
    (Fintype.card D : ℝ) ^ 2 * (Fintype.card V : ℝ) *
        (𝔼 v, (if v ∈ S then (1 : ℝ) else 0) *
          (G.walk ^ 2) (fun w ↦ if w ∈ Sᶜ then 1 else 0) v) ≤
      (2 * (Fintype.card D : ℝ) - 2) * (#(G.interedges S Sᶜ) : ℝ) := by
  change (Fintype.card D : ℝ) ^ 2 * (Fintype.card V : ℝ) *
      (𝔼 v, indVec S v * (G.walk ^ 2) (indVec Sᶜ) v) ≤ _
  have h2 : (Fintype.card D : ℝ) ^ 2 * (Fintype.card V : ℝ) *
        (𝔼 v, indVec S v * (G.walk ^ 2) (indVec Sᶜ) v) =
      ∑ w : V, G.dartDeg S w * G.dartDeg Sᶜ w := by
    rw [sq G.walk]
    have hcomp : ∀ v, (G.walk * G.walk) (indVec Sᶜ) v = G.walk (G.walk (indVec Sᶜ)) v :=
      fun v ↦ by rw [mul_apply_eq_comp]
    simp_rw [hcomp]
    rw [G.expect_mul_walk_comm, mul_assoc, Fintype.card_mul_expect]
    sum_ring [← card_mul_walk_indVec G]
  rw [h2, ← sum_add_sum_compl S]
  have hleft := (sum_interedges_fst G S Sᶜ (G.dartDeg S)).symm
  have hright : ∑ y ∈ Sᶜ, G.dartDeg S y * G.dartDeg Sᶜ y =
      ∑ e ∈ G.interedges S Sᶜ, G.dartDeg Sᶜ (G.neighbor e.1 e.2) := by
    rw [sum_interedges_neighbor G]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hleft, hright, ← sum_add_distrib]
  calc ∑ e ∈ G.interedges S Sᶜ, (G.dartDeg S e.1 + G.dartDeg Sᶜ (G.neighbor e.1 e.2))
      ≤ ∑ _e ∈ G.interedges S Sᶜ, (2 * ((Fintype.card D : ℝ) - 1)) := by
        refine sum_le_sum fun e he ↦ ?_
        obtain ⟨ha, hb⟩ := one_le_dartDeg_of_mem_interedges G he
        have hsum1 := dartDeg_add_compl G S e.1
        have hsum2 := dartDeg_add_compl G S (G.neighbor e.1 e.2)
        linarith
    _ = (2 * (Fintype.card D : ℝ) - 2) * (#(G.interedges S Sᶜ) : ℝ) := by
        rw [sum_const, nsmul_eq_mul]; ring

private theorem walk_three_expect_eq (S : Finset V) :
    (Fintype.card D : ℝ) ^ 3 * (Fintype.card V : ℝ) *
        (𝔼 v, indVec S v * (G.walk ^ 3) (indVec Sᶜ) v) =
      ∑ u : V, ∑ i : D, G.dartDeg S u * G.dartDeg Sᶜ (G.neighbor u i) := by
  have hcomp3 : ∀ v, (G.walk ^ 3) (indVec Sᶜ) v = G.walk (G.walk (G.walk (indVec Sᶜ))) v :=
    fun v ↦ by rw [pow_succ', sq, mul_apply_eq_comp, mul_apply_eq_comp]
  simp_rw [hcomp3]
  rw [G.expect_mul_walk_comm, mul_assoc, Fintype.card_mul_expect, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [walk_apply]
  calc (Fintype.card D : ℝ) ^ 3 *
          (G.walk (indVec S) u * 𝔼 i : D, G.walk (indVec Sᶜ) (G.neighbor u i))
      = ((Fintype.card D : ℝ) * G.walk (indVec S) u) *
          ((Fintype.card D : ℝ) *
            ((Fintype.card D : ℝ) * 𝔼 i : D, G.walk (indVec Sᶜ) (G.neighbor u i))) := by ring
    _ = G.dartDeg S u *
          ((Fintype.card D : ℝ) * ∑ i : D, G.walk (indVec Sᶜ) (G.neighbor u i)) := by
          rw [card_mul_walk_indVec G, Fintype.card_mul_expect]
    _ = ∑ i : D, G.dartDeg S u * G.dartDeg Sᶜ (G.neighbor u i) := by
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun i _ ↦ by rw [card_mul_walk_indVec G]

/-- **Combinatorial 3-step cut-walk upper bound:** for any regular multigraph
`G : RotationMap V D` of degree `d = |D|` on `n = |V|` vertices (self-loops and parallel edges
allowed) and any `S : Finset V`, the 3-step dart-walk count from `S` to `Sᶜ` is at most
`(3 d² - 4 d + 2) #(G.interedges S Sᶜ)`. -/
theorem walk_three_le_mul_card_interedges (S : Finset V) :
    (Fintype.card D : ℝ) ^ 3 * (Fintype.card V : ℝ) *
        (𝔼 v, (if v ∈ S then (1 : ℝ) else 0) *
          (G.walk ^ 3) (fun w ↦ if w ∈ Sᶜ then 1 else 0) v) ≤
      (3 * (Fintype.card D : ℝ) ^ 2 - 4 * (Fintype.card D : ℝ) + 2) *
        (#(G.interedges S Sᶜ) : ℝ) := by
  change (Fintype.card D : ℝ) ^ 3 * (Fintype.card V : ℝ) *
      (𝔼 v, indVec S v * (G.walk ^ 3) (indVec Sᶜ) v) ≤ _
  set d : ℝ := (Fintype.card D : ℝ)
  set p : V → ℝ := G.dartDeg S
  set q : V → ℝ := G.dartDeg Sᶜ
  have hsplitD : ∀ u : V, ∑ i : D, p u * q (G.neighbor u i) =
      (∑ i ∈ univ.filter (fun i : D ↦ G.neighbor u i ∈ S), p u * q (G.neighbor u i)) +
        ∑ i ∈ univ.filter (fun i : D ↦ G.neighbor u i ∈ Sᶜ), p u * q (G.neighbor u i) :=
    fun u ↦ by
      simpa only [mem_compl] using
        (sum_filter_add_sum_filter_not univ (fun i : D ↦ G.neighbor u i ∈ S)
          (fun i ↦ p u * q (G.neighbor u i))).symm
  rw [show d ^ 3 * (Fintype.card V : ℝ) *
      (𝔼 v, indVec S v * (G.walk ^ 3) (indVec Sᶜ) v) =
      ∑ u : V, ∑ i : D, p u * q (G.neighbor u i) from walk_three_expect_eq G S]
  simp_rw [hsplitD]
  rw [sum_add_distrib, ← sum_add_sum_compl S, ← sum_add_sum_compl S,
    ← sum_interedges_eq_sum_filter G S S (fun e ↦ p e.1 * q (G.neighbor e.1 e.2)),
    ← sum_interedges_eq_sum_filter G Sᶜ S (fun e ↦ p e.1 * q (G.neighbor e.1 e.2)),
    ← sum_interedges_eq_sum_filter G S Sᶜ (fun e ↦ p e.1 * q (G.neighbor e.1 e.2)),
    ← sum_interedges_eq_sum_filter G Sᶜ Sᶜ (fun e ↦ p e.1 * q (G.neighbor e.1 e.2))]
  have hSS : ∑ e ∈ G.interedges S S, p e.1 * q (G.neighbor e.1 e.2) ≤
      ∑ e ∈ G.interedges S Sᶜ, d * p e.1 := by
    rw [sum_interedges_rot G S S, sum_interedges_fst G S Sᶜ (fun x ↦ d * p x),
      sum_interedges_eq_sum_filter G S S]
    refine sum_le_sum fun u _ ↦ ?_
    calc ∑ i ∈ univ.filter (fun i : D ↦ G.neighbor u i ∈ S),
            p (G.rot (u, i)).1 * q (G.neighbor (G.rot (u, i)).1 (G.rot (u, i)).2)
        = ∑ i ∈ univ.filter (fun i : D ↦ G.neighbor u i ∈ S), q u * p (G.neighbor u i) :=
          sum_congr rfl fun i _ ↦ by
            simp only [neighbor_def, Prod.mk.eta, G.rot_rot]; ring
      _ ≤ ∑ _i ∈ univ.filter (fun i : D ↦ G.neighbor u i ∈ S), q u * d :=
          sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (dartDeg_le_card G S _) (dartDeg_nonneg G Sᶜ u)
      _ = d * p u * q u := by rw [sum_const, nsmul_eq_mul]; dsimp only [p, dartDeg]; ring
  have hScSc : ∑ e ∈ G.interedges Sᶜ Sᶜ, p e.1 * q (G.neighbor e.1 e.2) ≤
      ∑ e ∈ G.interedges S Sᶜ, d * q (G.neighbor e.1 e.2) := by
    rw [sum_interedges_neighbor G S Sᶜ (fun y ↦ d * q y), sum_interedges_eq_sum_filter G Sᶜ Sᶜ]
    refine sum_le_sum fun u _ ↦ ?_
    calc ∑ i ∈ univ.filter (fun i : D ↦ G.neighbor u i ∈ Sᶜ), p u * q (G.neighbor u i)
        ≤ ∑ _i ∈ univ.filter (fun i : D ↦ G.neighbor u i ∈ Sᶜ), p u * d :=
          sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (dartDeg_le_card G Sᶜ _) (dartDeg_nonneg G S u)
      _ = d * q u * p u := by rw [sum_const, nsmul_eq_mul]; dsimp only [q, dartDeg]; ring
  have hScS : ∑ e ∈ G.interedges Sᶜ S, p e.1 * q (G.neighbor e.1 e.2) =
      ∑ e ∈ G.interedges S Sᶜ, q e.1 * p (G.neighbor e.1 e.2) := by
    rw [sum_interedges_rot G Sᶜ S]
    exact sum_congr rfl fun e _ ↦ by
      rcases e with ⟨x, i⟩
      simp only [neighbor_def, Prod.mk.eta, G.rot_rot]; ring
  calc (∑ e ∈ G.interedges S S, p e.1 * q (G.neighbor e.1 e.2) +
          ∑ e ∈ G.interedges Sᶜ S, p e.1 * q (G.neighbor e.1 e.2)) +
        (∑ e ∈ G.interedges S Sᶜ, p e.1 * q (G.neighbor e.1 e.2) +
          ∑ e ∈ G.interedges Sᶜ Sᶜ, p e.1 * q (G.neighbor e.1 e.2))
      ≤ (∑ e ∈ G.interedges S Sᶜ, d * p e.1 +
          ∑ e ∈ G.interedges S Sᶜ, q e.1 * p (G.neighbor e.1 e.2)) +
        (∑ e ∈ G.interedges S Sᶜ, p e.1 * q (G.neighbor e.1 e.2) +
          ∑ e ∈ G.interedges S Sᶜ, d * q (G.neighbor e.1 e.2)) := by
        gcongr
        · exact hScS.le
    _ = ∑ e ∈ G.interedges S Sᶜ,
          (d * p e.1 + d * q (G.neighbor e.1 e.2) +
            p e.1 * q (G.neighbor e.1 e.2) + q e.1 * p (G.neighbor e.1 e.2)) := by sum_ring
    _ ≤ ∑ _e ∈ G.interedges S Sᶜ, (3 * d ^ 2 - 4 * d + 2) := by
        refine sum_le_sum fun e he ↦ ?_
        have hd1 : (1 : ℝ) ≤ d :=
          Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨e.2⟩)
        obtain ⟨ha1, hb1⟩ := one_le_dartDeg_of_mem_interedges G he
        have hbd : p (G.neighbor e.1 e.2) ≤ d := dartDeg_le_card G S _
        have hp1 : p e.1 = d - q e.1 := by linarith [dartDeg_add_compl G S e.1]
        have hq2 : q (G.neighbor e.1 e.2) = d - p (G.neighbor e.1 e.2) := by
          linarith [dartDeg_add_compl G S (G.neighbor e.1 e.2)]
        rw [hp1, hq2]
        have hnn1 : 0 ≤ (d - p (G.neighbor e.1 e.2)) * (q e.1 - 1) :=
          mul_nonneg (sub_nonneg.2 hbd) (sub_nonneg.2 ha1)
        have hnn2 : 0 ≤ (d - 1) * (p (G.neighbor e.1 e.2) - 1) :=
          mul_nonneg (sub_nonneg.2 hd1) (sub_nonneg.2 hb1)
        linarith [show (3 * d ^ 2 - 4 * d + 2) -
            (d * (d - q e.1) + d * (d - p (G.neighbor e.1 e.2)) +
              (d - q e.1) * (d - p (G.neighbor e.1 e.2)) + q e.1 * p (G.neighbor e.1 e.2)) =
            2 * ((d - p (G.neighbor e.1 e.2)) * (q e.1 - 1) +
              (d - 1) * (p (G.neighbor e.1 e.2) - 1)) by ring]
    _ = (3 * d ^ 2 - 4 * d + 2) * (#(G.interedges S Sᶜ) : ℝ) := by
        rw [sum_const, nsmul_eq_mul]; ring

end CutWalks

section SpectralBounds

private theorem coe_orthogonalWalk_pow (k : ℕ) (u : orthogonalSubmodule V) :
    (((G.orthogonalWalk ^ k) u : orthogonalSubmodule V) : EuclideanSpace ℝ V).ofLp =
      (G.walk ^ k) u.val.ofLp := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, coe_orthogonalWalk, ofLp_walkEuclidean,
      ih, pow_succ', mul_apply_eq_comp]

private theorem orthogonalWalk_pow_repr {r : ℕ}
    (hr : Module.finrank ℝ (orthogonalSubmodule V) = r) (k : ℕ)
    (u : orthogonalSubmodule V) (i : Fin r) :
    (G.isSymmetric_orthogonalWalk.eigenvectorBasis hr).repr ((G.orthogonalWalk ^ k) u) i =
      (G.isSymmetric_orthogonalWalk.eigenvalues hr i) ^ k *
        (G.isSymmetric_orthogonalWalk.eigenvectorBasis hr).repr u i := by
  induction k with
  | zero => simp only [pow_zero, one_apply_eq_self, one_mul]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have h := G.isSymmetric_orthogonalWalk.eigenvectorBasis_apply_self_apply hr
      ((G.orthogonalWalk ^ k) u) i
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    rw [h, ih, pow_succ', mul_assoc]

private theorem inner_sub_orthogonalWalk_pow_eq {r : ℕ}
    (hr : Module.finrank ℝ (orthogonalSubmodule V) = r) (k : ℕ)
    (u : orthogonalSubmodule V) :
    ⟪u, u - (G.orthogonalWalk ^ k) u⟫ =
      ∑ i : Fin r, (1 - (G.isSymmetric_orthogonalWalk.eigenvalues hr i) ^ k) *
        ((G.isSymmetric_orthogonalWalk.eigenvectorBasis hr).repr u i) ^ 2 := by
  let b := G.isSymmetric_orthogonalWalk.eigenvectorBasis hr
  rw [← b.repr.inner_map_map u (u - (G.orthogonalWalk ^ k) u), map_sub,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine sum_congr rfl fun i _ ↦ ?_
  change (b.repr u i - b.repr ((G.orthogonalWalk ^ k) u) i) * b.repr u i = _
  rw [orthogonalWalk_pow_repr G hr k u i]
  ring

private theorem norm_sq_orthogonalWalk_repr {r : ℕ}
    (hr : Module.finrank ℝ (orthogonalSubmodule V) = r) (u : orthogonalSubmodule V) :
    ‖u‖ ^ 2 = ∑ i : Fin r, ((G.isSymmetric_orthogonalWalk.eigenvectorBasis hr).repr u i) ^ 2 := by
  rw [← (G.isSymmetric_orthogonalWalk.eigenvectorBasis hr).repr.norm_map u,
    EuclideanSpace.real_norm_sq_eq]

variable [DecidableEq V]

private theorem centered_indVec_expect_zero (S : Finset V) :
    𝔼 v : V, ((Fintype.card V : ℝ) * indVec S v - (#S : ℝ)) = 0 := by
  rw [Fintype.expect_eq_sum_div_card, sum_sub_distrib, ← mul_sum, sum_indVec, sum_const,
    card_univ, nsmul_eq_mul, mul_comm, sub_self, zero_div]

private theorem centered_indVec_sum_sq (S : Finset V) :
    ∑ v : V, ((Fintype.card V : ℝ) * indVec S v - (#S : ℝ)) ^ 2 =
      (Fintype.card V : ℝ) * (#S : ℝ) * (#Sᶜ : ℝ) := by
  have hcompl : (#Sᶜ : ℝ) = (Fintype.card V : ℝ) - (#S : ℝ) := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, card_compl_add_card]
  rw [hcompl]
  calc ∑ v : V, ((Fintype.card V : ℝ) * indVec S v - (#S : ℝ)) ^ 2
      = ∑ v : V, ((Fintype.card V : ℝ) ^ 2 * indVec S v -
          2 * (Fintype.card V : ℝ) * (#S : ℝ) * indVec S v + (#S : ℝ) ^ 2) :=
        sum_congr rfl fun v _ ↦ by
          linear_combination ((Fintype.card V : ℝ) ^ 2) * indVec_mul_self S v
    _ = (Fintype.card V : ℝ) * (#S : ℝ) * ((Fintype.card V : ℝ) - (#S : ℝ)) := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_indVec, sum_const, card_univ,
          nsmul_eq_mul]; ring

private theorem inner_centered_sub_orthogonalWalk_pow [Nonempty D] (k : ℕ) (S : Finset V) :
    let u : orthogonalSubmodule V :=
      ⟨WithLp.toLp 2 (fun v ↦ (Fintype.card V : ℝ) * indVec S v - (#S : ℝ)),
        (mem_orthogonalSubmodule_iff _).2 (centered_indVec_expect_zero S)⟩
    ⟪u, u - (G.orthogonalWalk ^ k) u⟫ =
      (Fintype.card V : ℝ) ^ 3 * 𝔼 v, indVec S v * (G.walk ^ k) (indVec Sᶜ) v := by
  intro u
  set n : ℝ := (Fintype.card V : ℝ)
  change ⟪u.val, u.val - ((G.orthogonalWalk ^ k) u : EuclideanSpace ℝ V)⟫ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hsub : ∀ v : V, (u.val - ((G.orthogonalWalk ^ k) u : EuclideanSpace ℝ V)).ofLp v =
      n * (indVec S v - (G.walk ^ k) (indVec S) v) := fun v ↦ by
    rw [WithLp.ofLp_sub, coe_orthogonalWalk_pow G k u]
    have hz : u.val.ofLp = n • indVec S - fun _ ↦ (#S : ℝ) := rfl
    rw [hz, map_sub, map_smul, walk_pow_const]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsum_zero : ∑ v : V, (indVec S v - (G.walk ^ k) (indVec S) v) = 0 := by
    simp only [sum_sub_distrib, ← Fintype.card_mul_expect ((G.walk ^ k) (indVec S)),
      expect_walk_pow, Fintype.card_mul_expect, sub_self]
  have hpt : ∀ v : V, indVec S v * (indVec S v - (G.walk ^ k) (indVec S) v) =
      indVec S v * (G.walk ^ k) (indVec Sᶜ) v := fun v ↦ by
    have hone : indVec S + indVec Sᶜ = fun _ ↦ (1 : ℝ) := funext (indVec_add_compl S)
    have hwalk1 := congrFun (congrArg (G.walk ^ k) hone) v
    rw [map_add, walk_pow_const] at hwalk1
    simp only [Pi.add_apply] at hwalk1
    unfold indVec at *
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte, one_mul]
      linarith
    · simp only [hv, ↓reduceIte, zero_mul]
  calc ∑ v : V, (u.val - ((G.orthogonalWalk ^ k) u : EuclideanSpace ℝ V)).ofLp v * u.val.ofLp v
      = ∑ v : V, (n * (indVec S v - (G.walk ^ k) (indVec S) v)) * (n * indVec S v - (#S : ℝ)) :=
        sum_congr rfl fun v _ ↦ by rw [hsub]
    _ = n ^ 2 * (∑ v : V, indVec S v * (indVec S v - (G.walk ^ k) (indVec S) v)) -
          n * (#S : ℝ) * ∑ v : V, (indVec S v - (G.walk ^ k) (indVec S) v) := by
        sum_ring
    _ = n ^ 2 * ∑ v : V, indVec S v * (G.walk ^ k) (indVec Sᶜ) v := by
        rw [hsum_zero, mul_zero, sub_zero]
        exact congrArg (n ^ 2 * ·) (sum_congr rfl fun v _ ↦ hpt v)
    _ = n ^ 3 * 𝔼 v, indVec S v * (G.walk ^ k) (indVec Sᶜ) v := by
        dsimp only [n]
        rw [← Fintype.card_mul_expect]; ring

/-- Master polynomial spectral-to-cut inequality on `G : RotationMap V D`: for `1 ≤ k`, any lower
bound `α ≤ (1 - t ^ k) + c * (1 - t)` valid on `[-1, μ]` (`λ₂(G) ≤ μ`), paired with a `k`-step
cut-walk bound `≤ B * #(G.interedges S Sᶜ)`, yields the corresponding edge-expansion inequality. -/
private theorem spectral_poly_le_card_interedges {k : ℕ} (hk : 1 ≤ k) {μ c α B : ℝ}
    (hμ : G.secondEigenvalue ≤ μ)
    (hpoly : ∀ t : ℝ, -1 ≤ t → t ≤ μ → α ≤ (1 - t ^ k) + c * (1 - t))
    (S : Finset V)
    (hcut : (Fintype.card D : ℝ) ^ k * (Fintype.card V : ℝ) *
          (𝔼 v, indVec S v * (G.walk ^ k) (indVec Sᶜ) v) ≤
        B * (#(G.interedges S Sᶜ) : ℝ)) :
    α * (Fintype.card D : ℝ) ^ k * (#S : ℝ) * (#Sᶜ : ℝ) ≤
      (B + c * (Fintype.card D : ℝ) ^ (k - 1)) * (Fintype.card V : ℝ) *
        (#(G.interedges S Sᶜ) : ℝ) := by
  rcases isEmpty_or_nonempty D with hD | hD
  · have hcardD : Fintype.card D = 0 := Fintype.card_eq_zero
    have hinter : G.interedges S Sᶜ = ∅ := by
      ext p; exact False.elim (hD.false p.2)
    have hpow0 : (0 : ℝ) ^ k = 0 := zero_pow (by omega)
    simp only [hcardD, hinter, card_empty, Nat.cast_zero, hpow0, mul_zero, zero_mul, le_refl]
  · rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hV
    · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hV
      have hS : S = ∅ := Subsingleton.elim S ∅
      simp only [hV, hS, card_empty, Nat.cast_zero, mul_zero, zero_mul, le_refl]
    · set n : ℝ := (Fintype.card V : ℝ)
      set d : ℝ := (Fintype.card D : ℝ)
      have hn_pos : 0 < n := Nat.cast_pos.2 hV
      have hd_nn : 0 ≤ d := Nat.cast_nonneg _
      let u : orthogonalSubmodule V :=
        ⟨WithLp.toLp 2 (fun v ↦ n * indVec S v - (#S : ℝ)),
          (mem_orthogonalSubmodule_iff _).2 (centered_indVec_expect_zero S)⟩
      have hu_norm : ‖u‖ ^ 2 = n * (#S : ℝ) * (#Sᶜ : ℝ) := by
        change ‖(WithLp.toLp 2 (fun v ↦ n * indVec S v - (#S : ℝ)) : EuclideanSpace ℝ V)‖ ^ 2 = _
        rw [EuclideanSpace.real_norm_sq_eq, centered_indVec_sum_sq]
      let r := Module.finrank ℝ (orthogonalSubmodule V)
      have hr : Module.finrank ℝ (orthogonalSubmodule V) = r := rfl
      have hspec_low : α * ‖u‖ ^ 2 ≤
          ⟪u, u - (G.orthogonalWalk ^ k) u⟫ + c * ⟪u, u - (G.orthogonalWalk ^ 1) u⟫ := by
        rw [norm_sq_orthogonalWalk_repr G hr u, mul_sum,
          inner_sub_orthogonalWalk_pow_eq G hr k u, inner_sub_orthogonalWalk_pow_eq G hr 1 u,
          mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun i _ ↦ ?_
        have hlo : -1 ≤ G.isSymmetric_orthogonalWalk.eigenvalues hr i :=
          neg_le_of_abs_le
            ((G.abs_orthogonalWalk_eigenvalues_le hr i).trans G.spectralExpansion_le_one)
        have hhi : G.isSymmetric_orthogonalWalk.eigenvalues hr i ≤ μ :=
          (G.orthogonalWalk_eigenvalues_le_secondEigenvalue hr i).trans hμ
        have hp := hpoly _ hlo hhi
        simp only [pow_one]
        exact (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans_eq (by ring)
      rw [hu_norm, inner_centered_sub_orthogonalWalk_pow G k S,
        inner_centered_sub_orthogonalWalk_pow G 1 S, pow_one] at hspec_low
      have hmul_d := mul_le_mul_of_nonneg_left hspec_low (pow_nonneg hd_nn k)
      have hd_pow : d ^ k = d ^ (k - 1) * d := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      have h1step : d ^ k * (c * (n ^ 3 * 𝔼 v, indVec S v * G.walk (indVec Sᶜ) v)) =
          n ^ 2 * (c * d ^ (k - 1) * (#(G.interedges S Sᶜ) : ℝ)) := by
        calc d ^ k * (c * (n ^ 3 * 𝔼 v, indVec S v * G.walk (indVec Sᶜ) v))
            = n ^ 2 * (c * d ^ (k - 1) * (d * n * 𝔼 v, indVec S v * G.walk (indVec Sᶜ) v)) := by
              rw [hd_pow]; ring
          _ = n ^ 2 * (c * d ^ (k - 1) * (#(G.interedges S Sᶜ) : ℝ)) := by
              dsimp only [d, n]
              rw [card_mul_expect_indVec_walk_indVec G]
      have hkstep : d ^ k * (n ^ 3 * 𝔼 v, indVec S v * (G.walk ^ k) (indVec Sᶜ) v) ≤
          n ^ 2 * (B * (#(G.interedges S Sᶜ) : ℝ)) := by
        calc d ^ k * (n ^ 3 * 𝔼 v, indVec S v * (G.walk ^ k) (indVec Sᶜ) v)
            = n ^ 2 * (d ^ k * n * 𝔼 v, indVec S v * (G.walk ^ k) (indVec Sᶜ) v) := by ring
          _ ≤ n ^ 2 * (B * (#(G.interedges S Sᶜ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hcut (sq_nonneg n)
      have hcomb : n * (α * d ^ k * (#S : ℝ) * (#Sᶜ : ℝ)) ≤
          n * ((B + c * d ^ (k - 1)) * n * (#(G.interedges S Sᶜ) : ℝ)) := by
        linarith
      exact le_of_mul_le_mul_left hcomb hn_pos

/-- **One-sided 2-step spectral edge expansion (`G.secondEigenvalue ≤ μ`):** for any regular
multigraph `G : RotationMap V D` (`d = |D|`, `n = |V|`), any `μ ≥ G.secondEigenvalue`, and any
`S : Finset V`,
`2 (1 - μ) d² |S| |Sᶜ| ≤ ((3 - μ) d - 2) n #(G.interedges S Sᶜ)`.

Valid for all eigenvalues in `[-1, μ]` (including bipartite `-1`), with no `μ < 1` or `2 ≤ d`
restriction. Strictly beats 1-step mixing iff `1 - 2 / d < μ < 1` (`d - 2 < d μ < d`), and loses to
1-step whenever `μ < 1 - 2 / d`. -/
theorem walk2_le_card_interedges_compl_of_secondEigenvalue_le {μ : ℝ}
    (hμ : G.secondEigenvalue ≤ μ) (S : Finset V) :
    2 * (1 - μ) * (Fintype.card D : ℝ) ^ 2 * (#S : ℝ) * (#Sᶜ : ℝ) ≤
      ((3 - μ) * (Fintype.card D : ℝ) - 2) * (Fintype.card V : ℝ) *
        (#(G.interedges S Sᶜ) : ℝ) := by
  have h := spectral_poly_le_card_interedges G (k := 2) (by omega) hμ
    (c := 1 - μ) (α := 2 * (1 - μ)) (B := 2 * (Fintype.card D : ℝ) - 2)
    (fun t ht_lo ht_hi ↦ by
      have hprod : 0 ≤ (1 + t) * (μ - t) := mul_nonneg (by linarith) (by linarith)
      linarith [show (1 - t ^ 2) + (1 - μ) * (1 - t) - 2 * (1 - μ) =
        (1 + t) * (μ - t) by ring])
    S (G.walk_two_le_mul_card_interedges S)
  exact h.trans_eq (by rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one]; ring)

/-- **One-sided 2-step spectral edge expansion (`G.secondEigenvalue`):** in any regular multigraph
`G : RotationMap V D` (`d = |D|`, `n = |V|`),
`2 (1 - λ₂(G)) d² |S| |Sᶜ| ≤ ((3 - λ₂(G)) d - 2) n #(G.interedges S Sᶜ)`. -/
theorem walk2_le_card_interedges_compl (S : Finset V) :
    2 * (1 - G.secondEigenvalue) * (Fintype.card D : ℝ) ^ 2 * (#S : ℝ) * (#Sᶜ : ℝ) ≤
      ((3 - G.secondEigenvalue) * (Fintype.card D : ℝ) - 2) * (Fintype.card V : ℝ) *
        (#(G.interedges S Sᶜ) : ℝ) :=
  G.walk2_le_card_interedges_compl_of_secondEigenvalue_le le_rfl S

/-- **One-sided 3-step SOS spectral edge expansion (`G.secondEigenvalue ≤ μ`):** for any regular
multigraph `G : RotationMap V D` (`d = |D|`, `n = |V|`), any `μ ≥ G.secondEigenvalue`, and any
`S : Finset V`,
`(1 - μ) (1 + μ / 2)² d³ |S| |Sᶜ| ≤ ((3 - (3 / 4) μ²) d² - 4 d + 2) n #(G.interedges S Sᶜ)`.

Proved via `(1 - ν³) - (3 / 4) μ² (1 - ν) - (1 - μ)(1 + μ / 2)² = (μ - ν)(ν + μ / 2)² ≥ 0`, which
holds for all real `ν ≤ μ` (including bipartite `-1`) with no `μ < 1` or degree guard. As
`μ → 1⁻`, beats both 1-step and 2-step for every `d ≥ 2`, whereas at Ramanujan `d μ = 2 √(d - 1)`
it wins for `d ∈ {3, 4}`, loses to 2-step at `d = 5`, and loses to 1-step for every `d ≥ 6`. -/
theorem walk3_le_card_interedges_compl_of_secondEigenvalue_le {μ : ℝ}
    (hμ : G.secondEigenvalue ≤ μ) (S : Finset V) :
    (1 - μ) * (1 + μ / 2) ^ 2 * (Fintype.card D : ℝ) ^ 3 * (#S : ℝ) * (#Sᶜ : ℝ) ≤
      ((3 - (3 / 4 : ℝ) * μ ^ 2) * (Fintype.card D : ℝ) ^ 2 -
        4 * (Fintype.card D : ℝ) + 2) * (Fintype.card V : ℝ) *
        (#(G.interedges S Sᶜ) : ℝ) := by
  have h := spectral_poly_le_card_interedges G (k := 3) (by omega) hμ
    (c := -((3 / 4 : ℝ) * μ ^ 2)) (α := (1 - μ) * (1 + μ / 2) ^ 2)
    (B := 3 * (Fintype.card D : ℝ) ^ 2 - 4 * (Fintype.card D : ℝ) + 2)
    (fun t _ ht_hi ↦ by
      have hprod : 0 ≤ (μ - t) * (t + μ / 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith [show (1 - t ^ 3) + -((3 / 4 : ℝ) * μ ^ 2) * (1 - t) -
        (1 - μ) * (1 + μ / 2) ^ 2 = (μ - t) * (t + μ / 2) ^ 2 by ring])
    S (G.walk_three_le_mul_card_interedges S)
  exact h.trans_eq (by rw [show (3 - 1 : ℕ) = 2 by rfl]; ring)

/-- **One-sided 3-step SOS spectral edge expansion (`G.secondEigenvalue`):** in any regular
multigraph `G : RotationMap V D` (`d = |D|`, `n = |V|`),
`(1 - λ₂(G)) (1 + λ₂(G) / 2)² d³ |S| |Sᶜ| ≤
  ((3 - (3 / 4) λ₂(G)²) d² - 4 d + 2) n #(G.interedges S Sᶜ)`. -/
theorem walk3_le_card_interedges_compl (S : Finset V) :
    (1 - G.secondEigenvalue) * (1 + G.secondEigenvalue / 2) ^ 2 *
        (Fintype.card D : ℝ) ^ 3 * (#S : ℝ) * (#Sᶜ : ℝ) ≤
      ((3 - (3 / 4 : ℝ) * G.secondEigenvalue ^ 2) * (Fintype.card D : ℝ) ^ 2 -
        4 * (Fintype.card D : ℝ) + 2) * (Fintype.card V : ℝ) *
        (#(G.interedges S Sᶜ) : ℝ) :=
  G.walk3_le_card_interedges_compl_of_secondEigenvalue_le le_rfl S

end SpectralBounds

end Cslib.RotationMap

end

