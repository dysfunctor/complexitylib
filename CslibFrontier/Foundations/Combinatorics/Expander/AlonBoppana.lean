/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Cheeger
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Alon–Boppana Bound on `Cslib.RotationMap`

Following A. Nilli (*On the second eigenvalue of a graph*, 1991) and N. Alon (*Eigenvalues and
expanders*, 1986) (cf. [Hoory, Linial, and Wigderson, Section 5][HooryLinialWigderson2006]), this
module proves the algebraic Alon–Boppana spectral lower bound on arbitrary `d`-regular multigraphs
`G : RotationMap V D` (`d = |D| ≥ 2`, allowing parallel edges and self-loops):

1. Whenever two edges `(u₀, w₀)` and `(u₁, w₁)` have radius-`k` balls at graph distance at least
   `2` (`EdgeBallSeparated`), the geometric radial test function `w_i = (d - 1)^{-i/2}` yields
   `2 √(d - 1) - (2 √(d - 1) - 1) / (k + 1) ≤ d * G.secondEigenvalue`
   (`alonBoppana_secondEigenvalue_ge`).
2. A radius-1 star specialization yields `1 ≤ |D| * G.spectralExpansion ^ 2` once
   `|D| ^ 3 < |V|` (`one_le_card_mul_spectralExpansion_sq`).

## Main definitions

* `Cslib.RotationMap.ReachableIn`: graph reachability within at most `r` edges in a `RotationMap`.
* `Cslib.RotationMap.EdgeBallSeparated`: two edges whose radius-`k` balls lie at distance `≥ 2`.

## Main results

* `Cslib.RotationMap.alonBoppana_secondEigenvalue_ge`: Nilli's (1991) algebraic Alon–Boppana
  lower bound on arbitrary regular multigraphs.
* `Cslib.RotationMap.one_le_card_mul_spectralExpansion_sq`: unconditional `1 ≤ |D| * λ(G) ^ 2`
  for `|D| ≥ 2` and `|V| > |D| ^ 3`.

## References

* N. Alon, *Eigenvalues and expanders*, Combinatorica 6(2):83–96 (1986)
* [S. Hoory, N. Linial, and A. Wigderson, *Expander graphs and their applications*,
  Section 5][HooryLinialWigderson2006]
* A. Nilli, *On the second eigenvalue of a graph*, Discrete Mathematics 91(2):207–210 (1991)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators

/-- `G.ReachableIn r u v` holds when `v` is reachable from `u` by a walk of at most `r` edges in
the regular multigraph `G`. -/
@[expose] def ReachableIn {V D : Type*} (G : RotationMap V D) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | r + 1, u, v => G.ReachableIn r u v ∨ ∃ w i, G.ReachableIn r u w ∧ G.neighbor w i = v

/-- Zero-step reachability is vertex equality. -/
@[simp]
theorem reachableIn_zero {V D : Type*} (G : RotationMap V D) (u v : V) :
    G.ReachableIn 0 u v ↔ u = v :=
  Iff.rfl

/-- One-step expansion of `ReachableIn`. -/
@[simp]
theorem reachableIn_succ {V D : Type*} (G : RotationMap V D) (r : ℕ) (u v : V) :
    G.ReachableIn (r + 1) u v ↔
      G.ReachableIn r u v ∨ ∃ w i, G.ReachableIn r u w ∧ G.neighbor w i = v :=
  Iff.rfl

/-- Two edges `(u₀, w₀)` and `(u₁, w₁)` have radius-`k` balls at graph distance at least `2`:
no vertex reachable from `{u₀, w₀}` in at most `k + 1` steps is reachable from `{u₁, w₁}` in at
most `k` steps. -/
@[expose] def EdgeBallSeparated {V D : Type*} (G : RotationMap V D)
    (u₀ w₀ u₁ w₁ : V) (k : ℕ) : Prop :=
  ∀ v : V,
    (G.ReachableIn (k + 1) u₀ v ∨ G.ReachableIn (k + 1) w₀ v) →
    ¬ (G.ReachableIn k u₁ v ∨ G.ReachableIn k w₁ v)

private theorem reachableIn_refl {V D : Type*} (G : RotationMap V D) :
    ∀ (r : ℕ) (u : V), G.ReachableIn r u u
  | 0, _ => rfl
  | r + 1, u => Or.inl (reachableIn_refl G r u)

private theorem reachableIn_mono {V D : Type*} (G : RotationMap V D)
    {r s : ℕ} (h : r ≤ s) {u v : V} (huv : G.ReachableIn r u v) : G.ReachableIn s u v := by
  induction h with
  | refl => exact huv
  | step _ ih => exact Or.inl ih

private noncomputable def ballFinset {V D : Type*} [Fintype V] (G : RotationMap V D)
    (S : Finset V) (r : ℕ) : Finset V := by
  classical
  exact univ.filter fun v => ∃ s ∈ S, G.ReachableIn r s v

private theorem mem_ballFinset {V D : Type*} [Fintype V] (G : RotationMap V D)
    (S : Finset V) (r : ℕ) (v : V) :
    v ∈ ballFinset G S r ↔ ∃ s ∈ S, G.ReachableIn r s v := by
  classical
  simp only [ballFinset, mem_filter, mem_univ, true_and]

private theorem ballFinset_zero {V D : Type*} [Fintype V] (G : RotationMap V D) (S : Finset V) :
    ballFinset G S 0 = S := by
  ext v
  simp only [mem_ballFinset, reachableIn_zero, exists_eq_right]

private theorem ballFinset_mono {V D : Type*} [Fintype V] (G : RotationMap V D)
    (S : Finset V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    ballFinset G S r₁ ⊆ ballFinset G S r₂ := fun v hv => by
  obtain ⟨s, hs, hreach⟩ := (mem_ballFinset G S r₁ v).mp hv
  exact (mem_ballFinset G S r₂ v).mpr ⟨s, hs, reachableIn_mono G h hreach⟩

private theorem neighbor_mem_ballFinset_succ {V D : Type*} [Fintype V] (G : RotationMap V D)
    (S : Finset V) {r : ℕ} {v : V} (hv : v ∈ ballFinset G S r) (i : D) :
    G.neighbor v i ∈ ballFinset G S (r + 1) := by
  obtain ⟨s, hs, hreach⟩ := (mem_ballFinset G S r v).mp hv
  exact (mem_ballFinset G S (r + 1) _).mpr ⟨s, hs, Or.inr ⟨v, i, hreach, rfl⟩⟩

private noncomputable def layerFinset {V D : Type*} [Fintype V] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) : ℕ → Finset V
  | 0 => ballFinset G S 0
  | j + 1 => ballFinset G S (j + 1) \ ballFinset G S j

private theorem layerFinset_subset_ball {V D : Type*} [Fintype V] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) : ∀ j, layerFinset G S j ⊆ ballFinset G S j
  | 0 => Subset.rfl
  | _ + 1 => sdiff_subset

private theorem layerFinset_disjoint {V D : Type*} [Fintype V] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (layerFinset G S j₁) (layerFinset G S j₂) := by
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  obtain ⟨j₂', rfl⟩ : ∃ m, j₂ = m + 1 := ⟨j₂ - 1, by omega⟩
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  exact (mem_sdiff.mp hv₂).2
    (ballFinset_mono G S (by omega) (layerFinset_subset_ball G S j₁ hv₁))

private theorem biUnion_layerFinset {V D : Type*} [Fintype V] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) :
    ∀ k : ℕ, (range (k + 1)).biUnion (layerFinset G S) = ballFinset G S k
  | 0 => by rw [Nat.zero_add, range_one, Finset.singleton_biUnion]; rfl
  | k + 1 => by
    rw [range_add_one, biUnion_insert, biUnion_layerFinset G S k, layerFinset]
    exact sdiff_union_of_subset (ballFinset_mono G S (Nat.le_succ k))

private theorem exists_neighbor_in_prev_layer {V D : Type*} [Fintype V] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) {j : ℕ} {v : V} (hv : v ∈ layerFinset G S (j + 1)) :
    ∃ i : D, G.neighbor v i ∈ layerFinset G S j := by
  have hv_in : v ∈ ballFinset G S (j + 1) := (mem_sdiff.mp hv).1
  have hv_not : v ∉ ballFinset G S j := (mem_sdiff.mp hv).2
  obtain ⟨s, hs, hreach⟩ := (mem_ballFinset G S (j + 1) v).mp hv_in
  rcases hreach with hprev | ⟨w, i₀, hw, hwi⟩
  · exact (hv_not ((mem_ballFinset G S j v).mpr ⟨s, hs, hprev⟩)).elim
  · refine ⟨(G.rot (w, i₀)).2, ?_⟩
    have hrev : G.neighbor v (G.rot (w, i₀)).2 = w := by
      rw [← hwi]; exact G.neighbor_neighbor_rot w i₀
    rw [hrev]
    have hw_in : w ∈ ballFinset G S j := (mem_ballFinset G S j w).mpr ⟨s, hs, hw⟩
    cases j with
    | zero => exact hw_in
    | succ j' =>
      refine mem_sdiff.mpr ⟨hw_in, fun hw_prev => ?_⟩
      have hv_j : v ∈ ballFinset G S (j' + 1) := by
        rw [← hwi]; exact neighbor_mem_ballFinset_succ G S hw_prev i₀
      exact hv_not hv_j

private theorem card_interedges_layer_le {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) (j : ℕ)
    (hS : j = 0 → ∀ v ∈ S, ∃ i : D, G.neighbor v i ∈ S)
    {T : Finset V} (hT : Disjoint T (ballFinset G S j)) :
    #(G.interedges (layerFinset G S j) T) ≤ (Fintype.card D - 1) * #(layerFinset G S j) := by
  classical
  have hfiber : #(G.interedges (layerFinset G S j) T) =
      ∑ v ∈ layerFinset G S j, #{i : D | G.neighbor v i ∈ T} := by
    have hEq : G.interedges (layerFinset G S j) T =
        (layerFinset G S j).biUnion fun v =>
          (univ.filter fun i : D => G.neighbor v i ∈ T).image (fun i => (v, i)) := by
      ext ⟨v, i⟩
      simp only [mem_interedges, mem_biUnion, mem_image, mem_filter, mem_univ, true_and,
        Prod.mk.injEq]
      exact ⟨fun ⟨hv, hni⟩ => ⟨v, hv, i, hni, rfl, rfl⟩,
        fun ⟨_, hv', _, hni', h1, h2⟩ => h1 ▸ h2 ▸ ⟨hv', hni'⟩⟩
    rw [hEq, card_biUnion]
    · exact sum_congr rfl fun v _ =>
        card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
    · intro v₁ _ v₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ => by
        obtain ⟨_, _, rfl⟩ := mem_image.mp hp₁
        obtain ⟨_, _, heq⟩ := mem_image.mp hp₂
        exact hne (Prod.mk.inj heq).1.symm
  rw [hfiber]
  have hv_le (v : V) (hv : v ∈ layerFinset G S j) :
      #{i : D | G.neighbor v i ∈ T} ≤ Fintype.card D - 1 := by
    have hex : ∃ i₀ : D, G.neighbor v i₀ ∈ ballFinset G S j := by
      cases j with
      | zero =>
        rw [layerFinset, ballFinset_zero] at hv
        obtain ⟨i₀, hi₀⟩ := hS rfl v hv
        exact ⟨i₀, by rwa [ballFinset_zero]⟩
      | succ j' =>
        obtain ⟨i₀, hi₀⟩ := exists_neighbor_in_prev_layer G S hv
        exact ⟨i₀, ballFinset_mono G S (Nat.le_succ j') (layerFinset_subset_ball G S j' hi₀)⟩
    obtain ⟨i₀, hi₀⟩ := hex
    have hsub : (univ.filter fun i : D => G.neighbor v i ∈ T) ⊆ univ.erase i₀ := fun i hi =>
      mem_erase.mpr ⟨fun heq => Finset.disjoint_left.mp hT (mem_filter.mp hi).2 (heq ▸ hi₀),
        mem_univ i⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ i₀), card_univ])
  calc ∑ v ∈ layerFinset G S j, #{i : D | G.neighbor v i ∈ T}
      ≤ ∑ _v ∈ layerFinset G S j, (Fintype.card D - 1) := sum_le_sum hv_le
    _ = (Fintype.card D - 1) * #(layerFinset G S j) := by rw [sum_const, smul_eq_mul, mul_comm]

private theorem card_layer_succ_le_interedges {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) (j : ℕ) :
    #(layerFinset G S (j + 1)) ≤
      #(G.interedges (layerFinset G S (j + 1)) (layerFinset G S j)) := by
  refine Finset.card_le_card_of_surjOn Prod.fst fun v hv => ?_
  obtain ⟨i, hi⟩ := exists_neighbor_in_prev_layer G S hv
  exact ⟨(v, i), mem_interedges.mpr ⟨hv, hi⟩, rfl⟩

private theorem card_layer_succ_le_mul {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) (j : ℕ)
    (hS : j = 0 → ∀ v ∈ S, ∃ i : D, G.neighbor v i ∈ S) :
    #(layerFinset G S (j + 1)) ≤ (Fintype.card D - 1) * #(layerFinset G S j) := by
  calc #(layerFinset G S (j + 1))
      ≤ #(G.interedges (layerFinset G S (j + 1)) (layerFinset G S j)) :=
        card_layer_succ_le_interedges G S j
    _ = #(G.interedges (layerFinset G S j) (layerFinset G S (j + 1))) :=
        G.card_interedges_comm _ _
    _ ≤ (Fintype.card D - 1) * #(layerFinset G S j) :=
        card_interedges_layer_le G S j hS
          (Finset.disjoint_left.mpr fun _ hv => (mem_sdiff.mp hv).2)

private noncomputable def radialTest {V D : Type*} [Fintype V] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) (k : ℕ) (w : ℕ → ℝ) (v : V) : ℝ :=
  ∑ j ∈ range (k + 1), if v ∈ layerFinset G S j then w j else 0

private theorem radialTest_eq_on_layer {V D : Type*} [Fintype V] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) {k j : ℕ} (hj : j ≤ k) (w : ℕ → ℝ)
    {v : V} (hv : v ∈ layerFinset G S j) :
    radialTest G S k w v = w j := by
  unfold radialTest
  rw [sum_eq_single j]
  · simp only [hv, ↓reduceIte]
  · intro j' _ hne
    have hnot : v ∉ layerFinset G S j' :=
      Finset.disjoint_left.mp (layerFinset_disjoint G S hne.symm) hv
    simp only [hnot, ↓reduceIte]
  · intro hnot; exact (hnot (mem_range.mpr (Nat.lt_succ_of_le hj))).elim

private theorem radialTest_eq_zero_out {V D : Type*} [Fintype V] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) (k : ℕ) (w : ℕ → ℝ)
    {v : V} (hv : v ∉ ballFinset G S k) :
    radialTest G S k w v = 0 := by
  unfold radialTest
  refine sum_eq_zero fun j hj => ?_
  have hnot : v ∉ layerFinset G S j := fun hmem =>
    hv (ballFinset_mono G S (Nat.lt_succ_iff.mp (mem_range.mp hj))
      (layerFinset_subset_ball G S j hmem))
  simp only [hnot, ↓reduceIte]

private theorem dirichlet_eq_two_mul_sub {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (g : V → ℝ) :
    ∑ p : V × D, (g p.1 - g (G.neighbor p.1 p.2)) ^ 2 =
      2 * ((Fintype.card D : ℝ) * (∑ v : V, g v ^ 2) -
        ∑ v : V, ∑ i : D, g v * g (G.neighbor v i)) := by
  have hsum_neighbor_sq :
      ∑ v : V, ∑ i : D, g (G.neighbor v i) ^ 2 = (Fintype.card D : ℝ) * ∑ v : V, g v ^ 2 := by
    have h1 : ∑ p : V × D, g (G.neighbor p.1 p.2) ^ 2 = ∑ p : V × D, g p.1 ^ 2 :=
      Fintype.sum_bijective G.rot G.rot_involutive.bijective _ _ fun _ => rfl
    rw [← Fintype.sum_prod_type', h1, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [Fintype.sum_prod_type]
  have hexp : ∑ v : V, ∑ i : D, (g v - g (G.neighbor v i)) ^ 2 =
      (∑ v : V, ∑ _i : D, g v ^ 2) - 2 * (∑ v : V, ∑ i : D, g v * g (G.neighbor v i)) +
        ∑ v : V, ∑ i : D, g (G.neighbor v i) ^ 2 := by
    sum_ring [sub_sq]
  have hleft : ∑ v : V, ∑ _i : D, g v ^ 2 = (Fintype.card D : ℝ) * ∑ v : V, g v ^ 2 := by
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [hexp, hsum_neighbor_sq, hleft]; ring

private theorem layerCross_sum_eq_zero_of_out {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D]
    (G : RotationMap V D) (S : Finset V) (k : ℕ) (w : ℕ → ℝ) (p : V × D)
    (hout : p.1 ∉ ballFinset G S k ∨ G.neighbor p.1 p.2 ∉ ballFinset G S k) :
    ∑ j ∈ range k,
      ((if p ∈ G.interedges (layerFinset G S j) (layerFinset G S (j + 1))
        then (w j - w (j + 1)) ^ 2 else 0) +
       (if p ∈ G.interedges (layerFinset G S (j + 1)) (layerFinset G S j)
        then (w j - w (j + 1)) ^ 2 else 0)) = 0 := by
  classical
  refine sum_eq_zero fun j hj => ?_
  have hjk : j < k := mem_range.mp hj
  have h1 : p ∉ G.interedges (layerFinset G S j) (layerFinset G S (j + 1)) := by
    rw [mem_interedges]; intro h
    rcases hout with hu | hv
    · exact hu (ballFinset_mono G S (by omega) (layerFinset_subset_ball G S j h.1))
    · exact hv (ballFinset_mono G S (by omega) (layerFinset_subset_ball G S (j + 1) h.2))
  have h2 : p ∉ G.interedges (layerFinset G S (j + 1)) (layerFinset G S j) := by
    rw [mem_interedges]; intro h
    rcases hout with hu | hv
    · exact hu (ballFinset_mono G S (by omega) (layerFinset_subset_ball G S (j + 1) h.1))
    · exact hv (ballFinset_mono G S (by omega) (layerFinset_subset_ball G S j h.2))
  simp only [h1, h2, ↓reduceIte, add_zero]

private theorem radialTest_sq_diff_in_ball {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D]
    (G : RotationMap V D) (S : Finset V) (k : ℕ) (w : ℕ → ℝ) (p : V × D)
    {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k)
    (hua : p.1 ∈ layerFinset G S a) (hvb : G.neighbor p.1 p.2 ∈ layerFinset G S b) :
    (radialTest G S k w p.1 - radialTest G S k w (G.neighbor p.1 p.2)) ^ 2 =
      ∑ j ∈ range k,
        ((if p ∈ G.interedges (layerFinset G S j) (layerFinset G S (j + 1))
          then (w j - w (j + 1)) ^ 2 else 0) +
         (if p ∈ G.interedges (layerFinset G S (j + 1)) (layerFinset G S j)
          then (w j - w (j + 1)) ^ 2 else 0)) := by
  classical
  have hvu : G.neighbor (G.neighbor p.1 p.2) (G.rot p).2 = p.1 := G.neighbor_neighbor_rot p.1 p.2
  have hjb : b ≤ a + 1 ∧ a ≤ b + 1 := ⟨by
    by_contra hgt
    have h1 := neighbor_mem_ballFinset_succ G S (layerFinset_subset_ball G S a hua) p.2
    obtain ⟨b', rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    exact (mem_sdiff.mp hvb).2 (ballFinset_mono G S (by omega) h1), by
    by_contra hgt
    have h1 : p.1 ∈ ballFinset G S (b + 1) := by
      rw [← hvu]; exact neighbor_mem_ballFinset_succ G S (layerFinset_subset_ball G S b hvb) _
    obtain ⟨a', rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    exact (mem_sdiff.mp hua).2 (ballFinset_mono G S (by omega) h1)⟩
  rw [radialTest_eq_on_layer G S ha w hua, radialTest_eq_on_layer G S hb w hvb]
  have hnot_mem (j₁ j₂ : ℕ) (h : j₁ ≠ a ∨ j₂ ≠ b) :
      p ∉ G.interedges (layerFinset G S j₁) (layerFinset G S j₂) := by
    rw [mem_interedges]; intro hm
    rcases h with h1 | h2
    · exact Finset.disjoint_left.mp (layerFinset_disjoint G S h1) hm.1 hua
    · exact Finset.disjoint_left.mp (layerFinset_disjoint G S h2) hm.2 hvb
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain rfl : b = a + 1 := by omega
    rw [sum_eq_single a]
    · have h1 : p ∈ G.interedges (layerFinset G S a) (layerFinset G S (a + 1)) :=
        mem_interedges.mpr ⟨hua, hvb⟩
      have h2 := hnot_mem (a + 1) a (Or.inl (by omega))
      simp only [h1, h2, ↓reduceIte, add_zero]
    · intro j _ hjne
      have h1 := hnot_mem j (j + 1) (Or.inl hjne)
      have h2 := hnot_mem (j + 1) j (if h : j + 1 = a then Or.inr (by omega) else Or.inl h)
      simp only [h1, h2, ↓reduceIte, add_zero]
    · intro hnot; exact (hnot (mem_range.mpr (by omega))).elim
  · rw [sub_self, zero_pow two_ne_zero]; symm
    refine sum_eq_zero fun j _ => ?_
    have h1 := hnot_mem j (j + 1) (if h : j = a then Or.inr (by omega) else Or.inl h)
    have h2 := hnot_mem (j + 1) j (if h : j + 1 = a then Or.inr (by omega) else Or.inl h)
    simp only [h1, h2, ↓reduceIte, add_zero]
  · obtain rfl : a = b + 1 := by omega
    rw [sum_eq_single b]
    · have h1 := hnot_mem b (b + 1) (Or.inl (by omega))
      have h2 : p ∈ G.interedges (layerFinset G S (b + 1)) (layerFinset G S b) :=
        mem_interedges.mpr ⟨hua, hvb⟩
      simp only [h1, h2, ↓reduceIte, zero_add]; ring
    · intro j _ hjne
      have h1 := hnot_mem j (j + 1) (if h : j = b + 1 then Or.inr (by omega) else Or.inl h)
      have h2 := hnot_mem (j + 1) j (Or.inr hjne)
      simp only [h1, h2, ↓reduceIte, add_zero]
    · intro hnot; exact (hnot (mem_range.mpr (by omega))).elim

private theorem radialTest_sq_diff_eq {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D]
    (G : RotationMap V D) (S : Finset V) (k : ℕ) (w : ℕ → ℝ) (p : V × D) :
    (radialTest G S k w p.1 - radialTest G S k w (G.neighbor p.1 p.2)) ^ 2 =
      (∑ j ∈ range k,
        ((if p ∈ G.interedges (layerFinset G S j) (layerFinset G S (j + 1))
          then (w j - w (j + 1)) ^ 2 else 0) +
         (if p ∈ G.interedges (layerFinset G S (j + 1)) (layerFinset G S j)
          then (w j - w (j + 1)) ^ 2 else 0))) +
      ((if p ∈ G.interedges (layerFinset G S k) (ballFinset G S k)ᶜ then w k ^ 2 else 0) +
       (if p ∈ G.interedges (ballFinset G S k)ᶜ (layerFinset G S k) then w k ^ 2 else 0)) := by
  classical
  set u := p.1; set v := G.neighbor p.1 p.2
  have hvu : G.neighbor v (G.rot p).2 = u := G.neighbor_neighbor_rot p.1 p.2
  by_cases huB : u ∈ ballFinset G S k
  · obtain ⟨a, haR, hua⟩ := mem_biUnion.mp ((biUnion_layerFinset G S k).symm ▸ huB)
    have ha : a ≤ k := Nat.lt_succ_iff.mp (mem_range.mp haR)
    by_cases hvB : v ∈ ballFinset G S k
    · obtain ⟨b, hbR, hvb⟩ := mem_biUnion.mp ((biUnion_layerFinset G S k).symm ▸ hvB)
      have h1 : p ∉ G.interedges (layerFinset G S k) (ballFinset G S k)ᶜ := by
        rw [mem_interedges, mem_compl]; exact fun h => h.2 hvB
      have h2 : p ∉ G.interedges (ballFinset G S k)ᶜ (layerFinset G S k) := by
        rw [mem_interedges, mem_compl]; exact fun h => h.1 huB
      simp only [h1, h2, ↓reduceIte, add_zero]
      exact radialTest_sq_diff_in_ball G S k w p ha (Nat.lt_succ_iff.mp (mem_range.mp hbR)) hua hvb
    · have ha_eq : a = k := by
        by_contra hne
        exact hvB (ballFinset_mono G S (by omega)
          (neighbor_mem_ballFinset_succ G S (layerFinset_subset_ball G S a hua) p.2))
      subst a
      rw [layerCross_sum_eq_zero_of_out G S k w p (Or.inr hvB), zero_add,
        radialTest_eq_on_layer G S le_rfl w hua, radialTest_eq_zero_out G S k w hvB, sub_zero]
      have h1 : p ∈ G.interedges (layerFinset G S k) (ballFinset G S k)ᶜ :=
        mem_interedges.mpr ⟨hua, mem_compl.mpr hvB⟩
      have h2 : p ∉ G.interedges (ballFinset G S k)ᶜ (layerFinset G S k) := by
        rw [mem_interedges, mem_compl]; exact fun h => h.1 huB
      simp only [h1, h2, ↓reduceIte, add_zero]
  · rw [layerCross_sum_eq_zero_of_out G S k w p (Or.inl huB), zero_add]
    have h1 : p ∉ G.interedges (layerFinset G S k) (ballFinset G S k)ᶜ := by
      rw [mem_interedges]; exact fun h => huB (layerFinset_subset_ball G S k h.1)
    by_cases hvB : v ∈ ballFinset G S k
    · obtain ⟨b, hbR, hvb⟩ := mem_biUnion.mp ((biUnion_layerFinset G S k).symm ▸ hvB)
      have hb : b ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hbR)
      have hb_eq : b = k := by
        by_contra hne
        have hu_in : u ∈ ballFinset G S (b + 1) := by
          rw [← hvu]; exact neighbor_mem_ballFinset_succ G S (layerFinset_subset_ball G S b hvb) _
        exact huB (ballFinset_mono G S (by omega) hu_in)
      subst b
      have h2 : p ∈ G.interedges (ballFinset G S k)ᶜ (layerFinset G S k) :=
        mem_interedges.mpr ⟨mem_compl.mpr huB, hvb⟩
      rw [radialTest_eq_zero_out G S k w huB, radialTest_eq_on_layer G S le_rfl w hvb,
        zero_sub, neg_sq]
      simp only [h1, h2, ↓reduceIte, zero_add]
    · have h2 : p ∉ G.interedges (ballFinset G S k)ᶜ (layerFinset G S k) := by
        rw [mem_interedges]; exact fun h => hvB (layerFinset_subset_ball G S k h.2)
      rw [radialTest_eq_zero_out G S k w huB, radialTest_eq_zero_out G S k w hvB,
        sub_self, zero_pow two_ne_zero]
      simp only [h1, h2, ↓reduceIte, add_zero]

private theorem radialTest_norm_and_last_le {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (G : RotationMap V D) (hd : 2 ≤ Fintype.card D) (k : ℕ)
    (S : Finset V) (hS : ∀ v ∈ S, ∃ i : D, G.neighbor v i ∈ S) :
    let q : ℝ := (Fintype.card D : ℝ) - 1
    let w : ℕ → ℝ := fun j => (Real.sqrt q)⁻¹ ^ j
    (∑ v : V, radialTest G S k w v ^ 2 =
        ∑ j ∈ range (k + 1), (#(layerFinset G S j) : ℝ) * w j ^ 2) ∧
      ((k : ℝ) + 1) * ((#(layerFinset G S k) : ℝ) * w k ^ 2) ≤
        ∑ v : V, radialTest G S k w v ^ 2 := by
  classical
  intro q w
  have hq1 : (1 : ℝ) ≤ q := by
    have : (2 : ℝ) ≤ (Fintype.card D : ℝ) := by exact_mod_cast hd
    dsimp only [q]; linarith
  have hqpos : 0 < q := by linarith
  have hw_sq (j : ℕ) : w j ^ 2 = q⁻¹ ^ j := by
    dsimp only [w]; rw [← pow_mul, mul_comm j 2, pow_mul, inv_pow, Real.sq_sqrt hqpos.le]
  have hnorm_g : ∑ v : V, radialTest G S k w v ^ 2 =
      ∑ j ∈ range (k + 1), (#(layerFinset G S j) : ℝ) * w j ^ 2 := by
    have h1 : ∑ v : V, radialTest G S k w v ^ 2 =
        ∑ v ∈ ballFinset G S k, radialTest G S k w v ^ 2 := by
      symm
      refine sum_subset (subset_univ _) fun v _ hv => ?_
      rw [radialTest_eq_zero_out G S k w hv, zero_pow two_ne_zero]
    rw [h1, ← biUnion_layerFinset G S k, sum_biUnion]
    · refine sum_congr rfl fun j hj => ?_
      calc ∑ v ∈ layerFinset G S j, radialTest G S k w v ^ 2
          = ∑ _v ∈ layerFinset G S j, w j ^ 2 :=
            sum_congr rfl fun v hv => by
              rw [radialTest_eq_on_layer G S (Nat.lt_succ_iff.mp (mem_range.mp hj)) w hv]
        _ = (#(layerFinset G S j) : ℝ) * w j ^ 2 := by rw [sum_const, nsmul_eq_mul]
    · intro _ _ _ _ hne; exact layerFinset_disjoint G S hne
  have hmass_anti (j : ℕ) :
      (#(layerFinset G S (j + 1)) : ℝ) * w (j + 1) ^ 2 ≤
        (#(layerFinset G S j) : ℝ) * w j ^ 2 := by
    have hcardR : (#(layerFinset G S (j + 1)) : ℝ) ≤ q * (#(layerFinset G S j) : ℝ) := by
      have hN := card_layer_succ_le_mul G S j (fun _ => hS)
      have hcast : ((Fintype.card D - 1 : ℕ) : ℝ) = q := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hR : (#(layerFinset G S (j + 1)) : ℝ) ≤
          ((Fintype.card D - 1 : ℕ) : ℝ) * (#(layerFinset G S j) : ℝ) := by exact_mod_cast hN
      rwa [hcast] at hR
    rw [hw_sq, hw_sq, pow_succ]
    calc (#(layerFinset G S (j + 1)) : ℝ) * (q⁻¹ ^ j * q⁻¹)
        ≤ (q * (#(layerFinset G S j) : ℝ)) * (q⁻¹ ^ j * q⁻¹) :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = (q * q⁻¹) * ((#(layerFinset G S j) : ℝ) * q⁻¹ ^ j) := by ring
      _ = (#(layerFinset G S j) : ℝ) * q⁻¹ ^ j := by rw [mul_inv_cancel₀ hqpos.ne', one_mul]
  have hmass_le : ∀ {a b : ℕ}, a ≤ b →
      (#(layerFinset G S b) : ℝ) * w b ^ 2 ≤ (#(layerFinset G S a) : ℝ) * w a ^ 2 := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact (hmass_anti m).trans ih
  refine ⟨hnorm_g, ?_⟩
  rw [hnorm_g]
  calc ((k : ℝ) + 1) * ((#(layerFinset G S k) : ℝ) * w k ^ 2)
      = ∑ _j ∈ range (k + 1), (#(layerFinset G S k) : ℝ) * w k ^ 2 := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ ∑ j ∈ range (k + 1), (#(layerFinset G S j) : ℝ) * w j ^ 2 :=
        sum_le_sum fun j hj => hmass_le (Nat.lt_succ_iff.mp (mem_range.mp hj))

/-- Exact Dirichlet sum of a radial test function `radialTest G S k w` in terms of inter-layer
edge counts. -/
private theorem radialTest_dirichlet_eq {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (G : RotationMap V D) (S : Finset V) (k : ℕ) (w : ℕ → ℝ) :
    let g : V → ℝ := radialTest G S k w
    ∑ p : V × D, (g p.1 - g (G.neighbor p.1 p.2)) ^ 2 =
      2 * (∑ j ∈ range k,
        (#(G.interedges (layerFinset G S j) (layerFinset G S (j + 1))) : ℝ) *
          (w j - w (j + 1)) ^ 2) +
      2 * ((#(G.interedges (layerFinset G S k) (ballFinset G S k)ᶜ) : ℝ) * w k ^ 2) := by
  classical
  intro g
  have hsum_ite (E : Finset (V × D)) (c : ℝ) :
      ∑ p : V × D, (if p ∈ E then c else 0) = (#E : ℝ) * c := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
  have h1 : ∑ p : V × D, (g p.1 - g (G.neighbor p.1 p.2)) ^ 2 =
      (∑ j ∈ range k,
        ((∑ p : V × D,
            if p ∈ G.interedges (layerFinset G S j) (layerFinset G S (j + 1))
            then (w j - w (j + 1)) ^ 2 else 0) +
         (∑ p : V × D,
            if p ∈ G.interedges (layerFinset G S (j + 1)) (layerFinset G S j)
            then (w j - w (j + 1)) ^ 2 else 0))) +
      ((∑ p : V × D,
        if p ∈ G.interedges (layerFinset G S k) (ballFinset G S k)ᶜ then w k ^ 2 else 0) +
       (∑ p : V × D,
        if p ∈ G.interedges (ballFinset G S k)ᶜ (layerFinset G S k) then w k ^ 2 else 0)) := by
    sum_ring [g, radialTest_sq_diff_eq G S k w]
  rw [h1]
  simp_rw [hsum_ite, G.card_interedges_comm (layerFinset G S (_ + 1)),
    G.card_interedges_comm (ballFinset G S k)ᶜ]
  sum_ring

/-- Single-ball Nilli (1991) quadratic-form lower bound on a regular multigraph. -/
private theorem single_ball_quad_ge {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (G : RotationMap V D) (hd : 2 ≤ Fintype.card D) (k : ℕ)
    (S : Finset V) (hS : ∀ v ∈ S, ∃ i : D, G.neighbor v i ∈ S) :
    let q : ℝ := (Fintype.card D : ℝ) - 1
    let w : ℕ → ℝ := fun j => (Real.sqrt q)⁻¹ ^ j
    let g : V → ℝ := radialTest G S k w
    (2 * Real.sqrt q - (2 * Real.sqrt q - 1) / ((k : ℝ) + 1)) * (∑ v : V, g v ^ 2) ≤
      ∑ v : V, ∑ i : D, g v * g (G.neighbor v i) := by
  classical
  intro q w g
  have hq1 : (1 : ℝ) ≤ q := by
    have : (2 : ℝ) ≤ (Fintype.card D : ℝ) := by exact_mod_cast hd
    dsimp only [q]; linarith
  have hqpos : 0 < q := by linarith
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  have hsqq_ge1 : (1 : ℝ) ≤ Real.sqrt q := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq1
  obtain ⟨hnorm_g, hlast_le⟩ := radialTest_norm_and_last_le G hd k S hS
  have hdir_id := dirichlet_eq_two_mul_sub G g
  have hsum_dir := radialTest_dirichlet_eq G S k w
  have hcastq : ((Fintype.card D - 1 : ℕ) : ℝ) = q := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hstep_alg (j : ℕ) :
      q * (w j - w (j + 1)) ^ 2 = ((Fintype.card D : ℝ) - 2 * Real.sqrt q) * w j ^ 2 := by
    have hws : w (j + 1) = (Real.sqrt q)⁻¹ * w j := by dsimp only [w]; rw [pow_succ']
    have hsq : q * (1 - (Real.sqrt q)⁻¹) ^ 2 = (Fintype.card D : ℝ) - 2 * Real.sqrt q := by
      have h1 : q * (1 - (Real.sqrt q)⁻¹) ^ 2 = (Real.sqrt q * (1 - (Real.sqrt q)⁻¹)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hqpos.le]
      rw [h1, mul_sub, mul_one, mul_inv_cancel₀ hsqq_pos.ne']
      dsimp only [q]; nlinarith [Real.sq_sqrt hqpos.le]
    rw [hws]; calc q * (w j - (Real.sqrt q)⁻¹ * w j) ^ 2
        = (q * (1 - (Real.sqrt q)⁻¹) ^ 2) * w j ^ 2 := by ring
      _ = ((Fintype.card D : ℝ) - 2 * Real.sqrt q) * w j ^ 2 := by rw [hsq]
  have hE_le :
      (∑ j ∈ range k,
        (#(G.interedges (layerFinset G S j) (layerFinset G S (j + 1))) : ℝ) *
          (w j - w (j + 1)) ^ 2) +
      (#(G.interedges (layerFinset G S k) (ballFinset G S k)ᶜ) : ℝ) * w k ^ 2 ≤
        ((Fintype.card D : ℝ) - 2 * Real.sqrt q) * (∑ v : V, g v ^ 2) +
          (2 * Real.sqrt q - 1) * ((#(layerFinset G S k) : ℝ) * w k ^ 2) := by
    have hsum_le :
        (∑ j ∈ range k,
          (#(G.interedges (layerFinset G S j) (layerFinset G S (j + 1))) : ℝ) *
            (w j - w (j + 1)) ^ 2) +
        (#(G.interedges (layerFinset G S k) (ballFinset G S k)ᶜ) : ℝ) * w k ^ 2 ≤
          (∑ j ∈ range k,
            ((Fintype.card D : ℝ) - 2 * Real.sqrt q) * ((#(layerFinset G S j) : ℝ) * w j ^ 2)) +
          q * ((#(layerFinset G S k) : ℝ) * w k ^ 2) := by
      refine add_le_add (sum_le_sum fun j _ => ?_) ?_
      · have hleR : (#(G.interedges (layerFinset G S j) (layerFinset G S (j + 1))) : ℝ) ≤
            q * (#(layerFinset G S j) : ℝ) := by
          rw [← hcastq]
          exact_mod_cast card_interedges_layer_le G S j (fun _ => hS)
            (Finset.disjoint_left.mpr fun _ hv => (mem_sdiff.mp hv).2)
        calc (#(G.interedges (layerFinset G S j) (layerFinset G S (j + 1))) : ℝ) *
                (w j - w (j + 1)) ^ 2
            ≤ (q * (#(layerFinset G S j) : ℝ)) * (w j - w (j + 1)) ^ 2 :=
              mul_le_mul_of_nonneg_right hleR (sq_nonneg _)
          _ = (#(layerFinset G S j) : ℝ) * (q * (w j - w (j + 1)) ^ 2) := by ring
          _ = ((Fintype.card D : ℝ) - 2 * Real.sqrt q) *
                ((#(layerFinset G S j) : ℝ) * w j ^ 2) := by rw [hstep_alg]; ring
      · have hleR : (#(G.interedges (layerFinset G S k) (ballFinset G S k)ᶜ) : ℝ) ≤
            q * (#(layerFinset G S k) : ℝ) := by
          rw [← hcastq]; exact_mod_cast card_interedges_layer_le G S k (fun _ => hS)
            disjoint_compl_left
        calc (#(G.interedges (layerFinset G S k) (ballFinset G S k)ᶜ) : ℝ) * w k ^ 2
            ≤ (q * (#(layerFinset G S k) : ℝ)) * w k ^ 2 :=
              mul_le_mul_of_nonneg_right hleR (sq_nonneg _)
          _ = q * ((#(layerFinset G S k) : ℝ) * w k ^ 2) := by ring
    have hsplit :
        (∑ j ∈ range k,
          ((Fintype.card D : ℝ) - 2 * Real.sqrt q) * ((#(layerFinset G S j) : ℝ) * w j ^ 2)) +
        q * ((#(layerFinset G S k) : ℝ) * w k ^ 2) =
        ((Fintype.card D : ℝ) - 2 * Real.sqrt q) * (∑ v : V, g v ^ 2) +
          (2 * Real.sqrt q - 1) * ((#(layerFinset G S k) : ℝ) * w k ^ 2) := by
      rw [hnorm_g, sum_range_succ, mul_add, ← mul_sum]; dsimp only [q]; ring
    linarith
  have hdiv :
      (2 * Real.sqrt q - 1) * ((#(layerFinset G S k) : ℝ) * w k ^ 2) ≤
        ((2 * Real.sqrt q - 1) / ((k : ℝ) + 1)) * (∑ v : V, g v ^ 2) := by
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlast_le (show 0 ≤ 2 * Real.sqrt q - 1 by linarith)
    rw [div_mul_eq_mul_div, le_div_iff₀ hk1_pos]; linarith
  linarith

/-- Rayleigh-quotient combination of two disjointly supported test functions `g₀, g₁` with no
cross-edges: if both achieve quadratic-form ratio `≥ B`, then `B ≤ |D| * G.secondEigenvalue`. -/
private theorem secondEigenvalue_ge_of_disjoint_test_funcs {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (hV : 0 < Fintype.card V) (hD : 0 < Fintype.card D)
    (g₀ g₁ : V → ℝ) (B : ℝ)
    (hc₀_pos : 0 < ∑ v : V, g₁ v) (hsq₀_pos : 0 < ∑ v : V, g₀ v ^ 2)
    (hprod_zero : ∀ v : V, g₀ v * g₁ v = 0)
    (hno_cross₀₁ : ∀ v : V, ∀ i : D, g₀ v * g₁ (G.neighbor v i) = 0)
    (hno_cross₁₀ : ∀ v : V, ∀ i : D, g₁ v * g₀ (G.neighbor v i) = 0)
    (hq₀ : B * (∑ v : V, g₀ v ^ 2) ≤ ∑ v : V, ∑ i : D, g₀ v * g₀ (G.neighbor v i))
    (hq₁ : B * (∑ v : V, g₁ v ^ 2) ≤ ∑ v : V, ∑ i : D, g₁ v * g₁ (G.neighbor v i)) :
    B ≤ (Fintype.card D : ℝ) * G.secondEigenvalue := by
  set c₀ : ℝ := ∑ v : V, g₁ v
  set c₁ : ℝ := ∑ v : V, g₀ v
  let f : V → ℝ := fun v => c₀ * g₀ v - c₁ * g₁ v
  have hf_sum : ∑ v : V, f v = 0 := by
    simp only [f, sum_sub_distrib, ← mul_sum]; dsimp only [c₀, c₁]; ring
  have hf_exp : 𝔼 v, f v = 0 := by rw [Fintype.expect_eq_sum_div_card, hf_sum, zero_div]
  have hf_sq : ∑ v : V, f v ^ 2 = c₀ ^ 2 * (∑ v : V, g₀ v ^ 2) + c₁ ^ 2 * (∑ v : V, g₁ v ^ 2) := by
    have hpt (v : V) : f v ^ 2 = c₀ ^ 2 * g₀ v ^ 2 + c₁ ^ 2 * g₁ v ^ 2 := by
      dsimp only [f]; linear_combination -2 * c₀ * c₁ * hprod_zero v
    simp only [hpt, sum_add_distrib, ← mul_sum]
  have hf_sq_pos : 0 < ∑ v : V, f v ^ 2 := by
    rw [hf_sq]
    have hs1 : 0 ≤ ∑ v : V, g₁ v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [sq_pos_of_pos hc₀_pos, sq_nonneg c₁]
  have hf_quad :
      ∑ v : V, ∑ i : D, f v * f (G.neighbor v i) =
        c₀ ^ 2 * (∑ v : V, ∑ i : D, g₀ v * g₀ (G.neighbor v i)) +
        c₁ ^ 2 * (∑ v : V, ∑ i : D, g₁ v * g₁ (G.neighbor v i)) := by
    have hpt (v : V) (i : D) :
        f v * f (G.neighbor v i) =
          c₀ ^ 2 * (g₀ v * g₀ (G.neighbor v i)) + c₁ ^ 2 * (g₁ v * g₁ (G.neighbor v i)) := by
      dsimp only [f]
      linear_combination -(c₀ * c₁) * hno_cross₀₁ v i - (c₁ * c₀) * hno_cross₁₀ v i
    simp only [hpt, sum_add_distrib, ← mul_sum]
  have hquad_ge : B * (∑ v : V, f v ^ 2) ≤ ∑ v : V, ∑ i : D, f v * f (G.neighbor v i) := by
    rw [hf_sq, hf_quad]; nlinarith [sq_nonneg c₀, sq_nonneg c₁]
  have hray := G.expect_mul_walk_le_secondEigenvalue_mul hf_exp
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  have hdpos : (0 : ℝ) < (Fintype.card D : ℝ) := Nat.cast_pos.mpr hD
  have hexp_walk :
      𝔼 v, f v * G.walk f v =
        (∑ v : V, ∑ i : D, f v * f (G.neighbor v i)) /
          ((Fintype.card V : ℝ) * (Fintype.card D : ℝ)) := by
    sum_ring [Fintype.expect_eq_sum_div_card, walk_apply, div_eq_mul_inv, mul_inv]
  rw [hexp_walk, Fintype.expect_eq_sum_div_card] at hray
  have hmul :
      ∑ v : V, ∑ i : D, f v * f (G.neighbor v i) ≤
        ((Fintype.card D : ℝ) * G.secondEigenvalue) * (∑ v : V, f v ^ 2) := by
    have h1 := (div_le_iff₀ (mul_pos hVpos hdpos)).mp hray
    have h2 : G.secondEigenvalue * ((∑ v : V, f v ^ 2) / (Fintype.card V : ℝ)) *
        ((Fintype.card V : ℝ) * (Fintype.card D : ℝ)) =
        ((Fintype.card D : ℝ) * G.secondEigenvalue) * (∑ v : V, f v ^ 2) := by
      field_simp [hVpos.ne']
    linarith
  exact le_of_mul_le_mul_right (hquad_ge.trans hmul) hf_sq_pos

/-- Nilli's (1991) algebraic Alon–Boppana lower bound on arbitrary regular multigraphs
(parallel edges and self-loops allowed; cf. Alon 1986, Nilli 1991,
[Hoory, Linial, and Wigderson, Section 5][HooryLinialWigderson2006]):
if two edges `(u₀, w₀)` and `(u₁, w₁)` have radius-`k` balls at distance at least `2`, then
`2 * √(|D| - 1) - (2 * √(|D| - 1) - 1) / (k + 1) ≤ |D| * G.secondEigenvalue`. -/
theorem alonBoppana_secondEigenvalue_ge {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (hd : 2 ≤ Fintype.card D) (k : ℕ)
    (u₀ w₀ u₁ w₁ : V) (he₀ : ∃ i : D, G.neighbor u₀ i = w₀)
    (he₁ : ∃ i : D, G.neighbor u₁ i = w₁)
    (hsep : EdgeBallSeparated G u₀ w₀ u₁ w₁ k) :
    2 * Real.sqrt ((Fintype.card D : ℝ) - 1) -
      (2 * Real.sqrt ((Fintype.card D : ℝ) - 1) - 1) / ((k : ℝ) + 1) ≤
      (Fintype.card D : ℝ) * G.secondEigenvalue := by
  classical
  have hS_closed (u w : V) (he : ∃ i : D, G.neighbor u i = w) :
      ∀ v ∈ ({u, w} : Finset V), ∃ i : D, G.neighbor v i ∈ ({u, w} : Finset V) := by
    obtain ⟨i₀, hi₀⟩ := he; intro v hv
    rcases mem_insert.mp hv with rfl | hv'
    · exact ⟨i₀, mem_insert_of_mem (mem_singleton.mpr hi₀)⟩
    · rw [mem_singleton.mp hv']
      refine ⟨(G.rot (u, i₀)).2, ?_⟩
      have hrev : G.neighbor w (G.rot (u, i₀)).2 = u := by
        rw [← hi₀]; exact G.neighbor_neighbor_rot u i₀
      rw [hrev]; exact mem_insert_self u {w}
  set S₀ : Finset V := {u₀, w₀}; set S₁ : Finset V := {u₁, w₁}
  set q : ℝ := (Fintype.card D : ℝ) - 1
  set w : ℕ → ℝ := fun j => (Real.sqrt q)⁻¹ ^ j
  have hq1 : (1 : ℝ) ≤ q := by
    have : (2 : ℝ) ≤ (Fintype.card D : ℝ) := by exact_mod_cast hd
    dsimp only [q]; linarith
  have hw_pos (j : ℕ) : 0 < w j := pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))) j
  have hg_nonneg (S : Finset V) (v : V) : 0 ≤ radialTest G S k w v :=
    sum_nonneg fun j _ => by split_ifs <;> [exact (hw_pos j).le; exact le_rfl]
  have hg_seed (S : Finset V) {v : V} (hv : v ∈ S) : 0 < radialTest G S k w v := by
    have hv0 : v ∈ layerFinset G S 0 := by rw [layerFinset, ballFinset_zero]; exact hv
    rw [radialTest_eq_on_layer G S (Nat.zero_le k) w hv0]; exact hw_pos 0
  have hmem_pair (u x : V) (r : ℕ) (v : V) :
      v ∈ ballFinset G ({u, x} : Finset V) r ↔ G.ReachableIn r u v ∨ G.ReachableIn r x v := by
    rw [mem_ballFinset]
    exact ⟨fun ⟨s, hs, hr⟩ => (mem_insert.mp hs).elim (· ▸ Or.inl hr)
        (fun hs' => Or.inr (mem_singleton.mp hs' ▸ hr)),
      fun h => h.elim (fun hr => ⟨u, mem_insert_self _ _, hr⟩)
        (fun hr => ⟨x, mem_insert_of_mem (mem_singleton_self _), hr⟩)⟩
  have hdisj : Disjoint (ballFinset G S₀ k) (ballFinset G S₁ k) :=
    Finset.disjoint_left.mpr fun v hv₀ hv₁ =>
      hsep v ((hmem_pair u₀ w₀ (k + 1) v).mp (ballFinset_mono G S₀ (Nat.le_succ k) hv₀))
        ((hmem_pair u₁ w₁ k v).mp hv₁)
  refine secondEigenvalue_ge_of_disjoint_test_funcs G
    (by have : Nonempty V := ⟨u₀⟩; exact Fintype.card_pos) (by omega)
    (radialTest G S₀ k w) (radialTest G S₁ k w) _
    (lt_of_lt_of_le (hg_seed S₁ (mem_insert_self u₁ {w₁}))
      (single_le_sum (fun v _ => hg_nonneg S₁ v) (mem_univ u₁)))
    (lt_of_lt_of_le (sq_pos_of_pos (hg_seed S₀ (mem_insert_self u₀ {w₀})))
      (single_le_sum (fun v _ => sq_nonneg _) (mem_univ u₀)))
    (fun v => by
      by_cases hv : v ∈ ballFinset G S₀ k
      · rw [radialTest_eq_zero_out G S₁ k w (Finset.disjoint_left.mp hdisj hv), mul_zero]
      · rw [radialTest_eq_zero_out G S₀ k w hv, zero_mul])
    (fun v i => by
      by_cases hv : v ∈ ballFinset G S₀ k
      · have hni : G.neighbor v i ∉ ballFinset G S₁ k := fun hmem =>
          hsep _ ((hmem_pair u₀ w₀ (k + 1) _).mp (neighbor_mem_ballFinset_succ G S₀ hv i))
            ((hmem_pair u₁ w₁ k _).mp hmem)
        rw [radialTest_eq_zero_out G S₁ k w hni, mul_zero]
      · rw [radialTest_eq_zero_out G S₀ k w hv, zero_mul])
    (fun v i => by
      by_cases hni : G.neighbor v i ∈ ballFinset G S₀ k
      · have hv : v ∉ ballFinset G S₁ k := fun hmem => by
          have hv_in : v ∈ ballFinset G S₀ (k + 1) := by
            rw [← G.neighbor_neighbor_rot v i]
            exact neighbor_mem_ballFinset_succ G S₀ hni (G.rot (v, i)).2
          exact hsep v ((hmem_pair u₀ w₀ (k + 1) v).mp hv_in) ((hmem_pair u₁ w₁ k v).mp hmem)
        rw [radialTest_eq_zero_out G S₁ k w hv, zero_mul]
      · rw [radialTest_eq_zero_out G S₀ k w hni, mul_zero])
    (single_ball_quad_ge G hd k S₀ (hS_closed u₀ w₀ he₀))
    (single_ball_quad_ge G hd k S₁ (hS_closed u₁ w₁ he₁))

private theorem card_filter_fst_eq {V D : Type*} [Fintype V] [Fintype D]
    (v₀ : V) (P : V → D → Prop) [DecidablePred (fun p : V × D => p.1 = v₀ ∧ P p.1 p.2)]
    [DecidablePred (P v₀)] :
    #(univ.filter fun p : V × D => p.1 = v₀ ∧ P p.1 p.2) = #{i : D | P v₀ i} :=
  Finset.card_bij (fun p _ => p.2)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_univ _, h1 ▸ h2⟩)
    (fun _ hp₁ _ hp₂ h => Prod.ext ((mem_filter.mp hp₁).2.1.trans (mem_filter.mp hp₂).2.1.symm) h)
    (fun i hi => ⟨(v₀, i), mem_filter.mpr ⟨mem_univ _, rfl, (mem_filter.mp hi).2⟩, rfl⟩)

/-- Radius-1 star quadratic-form lower bound on darts incident to `v₀`. -/
private theorem single_star_quad_sum_ge {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (G : RotationMap V D) [Nonempty D] (v₀ : V) :
    let d : ℝ := (Fintype.card D : ℝ)
    let s : ℕ := #{i : D | G.neighbor v₀ i = v₀}
    let g : V → ℝ := fun v =>
      if v = v₀ then Real.sqrt d else if v ∈ ballFinset G {v₀} 1 then 1 else 0
    (s : ℝ) * d + 2 * ((Fintype.card D - s : ℕ) : ℝ) * Real.sqrt d ≤
      ∑ v : V, ∑ i : D, g v * g (G.neighbor v i) := by
  classical
  intro d s g
  have hdpos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hg_nonneg (v : V) : 0 ≤ g v := by dsimp only [g]; split_ifs <;> positivity
  let E_loop : Finset (V × D) := univ.filter fun p => p.1 = v₀ ∧ G.neighbor p.1 p.2 = v₀
  let E_out : Finset (V × D) := univ.filter fun p => p.1 = v₀ ∧ G.neighbor p.1 p.2 ≠ v₀
  let E_in : Finset (V × D) := univ.filter fun p => p.1 ≠ v₀ ∧ G.neighbor p.1 p.2 = v₀
  have hdisj1 : Disjoint E_loop E_out :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
  have hdisj2 : Disjoint (E_loop ∪ E_out) E_in :=
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      (mem_union.mp h1).elim (fun h => (mem_filter.mp h2).2.1 (mem_filter.mp h).2.1)
        (fun h => (mem_filter.mp h2).2.1 (mem_filter.mp h).2.1)
  have hcard_loop : #E_loop = s := card_filter_fst_eq v₀ (fun u i => G.neighbor u i = v₀)
  have hcard_out : #E_out = Fintype.card D - s := by
    have h1 : #E_out = #{i : D | ¬ G.neighbor v₀ i = v₀} :=
      card_filter_fst_eq v₀ (fun u i => G.neighbor u i ≠ v₀)
    have hadd := card_filter_add_card_filter_not (s := (univ : Finset D))
      (fun i => G.neighbor v₀ i = v₀)
    rw [card_univ] at hadd; change s + #{i : D | ¬ G.neighbor v₀ i = v₀} = Fintype.card D at hadd
    omega
  have hcard_in : #E_in = #E_out :=
    Finset.card_bij (fun p _ => G.rot p)
      (fun p hp => by
        obtain ⟨h1, h2⟩ := (mem_filter.mp hp).2
        exact mem_filter.mpr ⟨mem_univ _, h2, (G.neighbor_neighbor_rot p.1 p.2).symm ▸ h1⟩)
      (fun _ _ _ _ h => G.rot_involutive.injective h)
      (fun q hq => by
        obtain ⟨h1, h2⟩ := (mem_filter.mp hq).2
        exact ⟨G.rot q, mem_filter.mpr ⟨mem_univ _, h2, (G.neighbor_neighbor_rot q.1 q.2).trans h1⟩,
          G.rot_rot q⟩)
  rw [← Fintype.sum_prod_type']
  have hsub : ∑ p ∈ (E_loop ∪ E_out) ∪ E_in, g p.1 * g (G.neighbor p.1 p.2) ≤
      ∑ p : V × D, g p.1 * g (G.neighbor p.1 p.2) :=
    sum_le_univ_sum_of_nonneg fun p => mul_nonneg (hg_nonneg p.1) (hg_nonneg _)
  rw [sum_union hdisj2, sum_union hdisj1] at hsub
  have hloop_sum : ∑ p ∈ E_loop, g p.1 * g (G.neighbor p.1 p.2) = (s : ℝ) * d := by
    calc ∑ p ∈ E_loop, g p.1 * g (G.neighbor p.1 p.2)
        = ∑ _p ∈ E_loop, d := sum_congr rfl fun p hp => by
          obtain ⟨h1, h2⟩ := (mem_filter.mp hp).2
          rw [h2, h1]; simp only [g, ↓reduceIte, Real.mul_self_sqrt hdpos.le]
      _ = (s : ℝ) * d := by rw [sum_const, hcard_loop, nsmul_eq_mul]
  have hout_sum : ∑ p ∈ E_out, g p.1 * g (G.neighbor p.1 p.2) =
      ((Fintype.card D - s : ℕ) : ℝ) * Real.sqrt d := by
    calc ∑ p ∈ E_out, g p.1 * g (G.neighbor p.1 p.2)
        = ∑ _p ∈ E_out, Real.sqrt d := sum_congr rfl fun p hp => by
          rcases p with ⟨u, i⟩; obtain ⟨h1, h2⟩ := (mem_filter.mp hp).2
          dsimp only at h1 h2 ⊢; subst h1
          have hmem : G.neighbor u i ∈ ballFinset G {u} 1 :=
            (mem_ballFinset G {u} 1 _).mpr ⟨u, mem_singleton_self u, Or.inr ⟨u, i, rfl, rfl⟩⟩
          simp only [g, ↓reduceIte, h2, hmem, mul_one]
      _ = ((Fintype.card D - s : ℕ) : ℝ) * Real.sqrt d := by
          rw [sum_const, hcard_out, nsmul_eq_mul]
  have hin_sum : ∑ p ∈ E_in, g p.1 * g (G.neighbor p.1 p.2) =
      ((Fintype.card D - s : ℕ) : ℝ) * Real.sqrt d := by
    calc ∑ p ∈ E_in, g p.1 * g (G.neighbor p.1 p.2)
        = ∑ _p ∈ E_in, Real.sqrt d := sum_congr rfl fun p hp => by
          obtain ⟨h1, h2⟩ := (mem_filter.mp hp).2
          have hrev : G.neighbor v₀ (G.rot p).2 = p.1 := by
            rw [← h2]; exact G.neighbor_neighbor_rot p.1 p.2
          have hmem : p.1 ∈ ballFinset G {v₀} 1 :=
            (mem_ballFinset G {v₀} 1 _).mpr ⟨v₀, mem_singleton_self v₀,
              Or.inr ⟨v₀, (G.rot p).2, rfl, hrev⟩⟩
          rw [h2]; simp only [g, h1, hmem, ↓reduceIte, one_mul]
      _ = ((Fintype.card D - s : ℕ) : ℝ) * Real.sqrt d := by
          rw [sum_const, hcard_in, hcard_out, nsmul_eq_mul]
  linarith

/-- Radius-1 star quadratic-form lower bound around a single vertex `v₀`:
`√|D| * ∑ v, g v ^ 2 ≤ ∑ v, ∑ i, g v * g (G.neighbor v i)`. -/
private theorem single_star_quad_ge {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (G : RotationMap V D) [Nonempty D] (v₀ : V) :
    let d : ℝ := (Fintype.card D : ℝ)
    let g : V → ℝ := fun v =>
      if v = v₀ then Real.sqrt d else if v ∈ ballFinset G {v₀} 1 then 1 else 0
    Real.sqrt d * (∑ v : V, g v ^ 2) ≤ ∑ v : V, ∑ i : D, g v * g (G.neighbor v i) := by
  classical
  intro d g
  have hd1 : (1 : ℝ) ≤ d := by
    dsimp only [d]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card D)
  have hdpos : 0 < d := by linarith
  have hsqd_le : Real.sqrt d ≤ d := by
    have h1 : (1 : ℝ) ≤ Real.sqrt d := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd1
    nlinarith [Real.sq_sqrt hdpos.le]
  let A₁ : Finset V := ballFinset G {v₀} 1 \ {v₀}
  let s : ℕ := #{i : D | G.neighbor v₀ i = v₀}
  have hs_le : s ≤ Fintype.card D := card_filter_le _ _
  have hA₁_card : #A₁ ≤ Fintype.card D - s := by
    have hsub : A₁ ⊆ (univ.filter fun i : D => G.neighbor v₀ i ≠ v₀).image (G.neighbor v₀) := by
      intro w hw
      have hwne : w ≠ v₀ := fun heq => (mem_sdiff.mp hw).2 (mem_singleton.mpr heq)
      obtain ⟨s', hs', hreach⟩ := (mem_ballFinset G {v₀} 1 w).mp (mem_sdiff.mp hw).1
      rw [mem_singleton.mp hs'] at hreach
      rcases hreach with h0 | ⟨u, i, hu, hui⟩
      · exact (hwne h0.symm).elim
      · rw [reachableIn_zero] at hu; subst hu
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hui.symm ▸ hwne⟩, hui⟩
    have hcomp : #{i : D | G.neighbor v₀ i ≠ v₀} = Fintype.card D - s := by
      have hadd := card_filter_add_card_filter_not (s := (univ : Finset D))
        (fun i => G.neighbor v₀ i = v₀)
      rw [card_univ] at hadd; simp only [ne_eq]; dsimp only [s] at hadd ⊢; omega
    exact (card_le_card hsub).trans (card_image_le.trans_eq hcomp)
  have hnorm_g : ∑ v : V, g v ^ 2 = d + (#A₁ : ℝ) := by
    have hv₀_mem : v₀ ∈ ballFinset G {v₀} 1 :=
      (mem_ballFinset G {v₀} 1 v₀).mpr ⟨v₀, mem_singleton_self v₀, reachableIn_refl G 1 v₀⟩
    have hsupp : ∑ v : V, g v ^ 2 = ∑ v ∈ ballFinset G {v₀} 1, g v ^ 2 := by
      symm; refine sum_subset (subset_univ _) fun v _ hv => ?_
      have hvne : v ≠ v₀ := fun heq => hv (heq ▸ hv₀_mem)
      simp only [g, hvne, hv, ↓reduceIte, zero_pow two_ne_zero]
    have hunion : ballFinset G {v₀} 1 = insert v₀ A₁ := by
      ext v; simp only [A₁, mem_insert, mem_sdiff, mem_singleton]
      by_cases hv : v = v₀ <;> simp [hv, hv₀_mem]
    rw [hsupp, hunion, sum_insert (fun h => (mem_sdiff.mp h).2 (mem_singleton_self v₀))]
    have hg0 : g v₀ ^ 2 = d := by simp only [g, ↓reduceIte, Real.sq_sqrt hdpos.le]
    have hgA : ∑ v ∈ A₁, g v ^ 2 = (#A₁ : ℝ) := by
      calc ∑ v ∈ A₁, g v ^ 2
          = ∑ _v ∈ A₁, (1 : ℝ) := sum_congr rfl fun v hv => by
            have hvne : v ≠ v₀ := fun heq => (mem_sdiff.mp hv).2 (mem_singleton.mpr heq)
            simp only [g, hvne, (mem_sdiff.mp hv).1, ↓reduceIte, one_pow]
        _ = (#A₁ : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    rw [hg0, hgA]
  have hquad_ge := single_star_quad_sum_ge G v₀
  change (s : ℝ) * d + 2 * ((Fintype.card D - s : ℕ) : ℝ) * Real.sqrt d ≤
    ∑ v : V, ∑ i : D, g v * g (G.neighbor v i) at hquad_ge
  have hA₁_leR : (#A₁ : ℝ) ≤ d - (s : ℝ) := by
    have h1 : (#A₁ : ℝ) ≤ ((Fintype.card D - s : ℕ) : ℝ) := by exact_mod_cast hA₁_card
    rwa [Nat.cast_sub hs_le] at h1
  have hds_cast : ((Fintype.card D - s : ℕ) : ℝ) = d - (s : ℝ) := Nat.cast_sub hs_le
  rw [hds_cast] at hquad_ge
  have hd1 : (1 : ℝ) ≤ d := by
    change (1 : ℝ) ≤ (Fintype.card D : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := D))
  have hsqrt_le_d : Real.sqrt d ≤ d := by
    nlinarith [Real.sq_sqrt hdpos.le, Real.sqrt_nonneg d, hd1]
  have hsd : (s : ℝ) * Real.sqrt d ≤ (s : ℝ) * d :=
    mul_le_mul_of_nonneg_left hsqrt_le_d (Nat.cast_nonneg s)
  have hA_mul : Real.sqrt d * (#A₁ : ℝ) ≤ Real.sqrt d * (d - (s : ℝ)) :=
    mul_le_mul_of_nonneg_left hA₁_leR (Real.sqrt_nonneg d)
  rw [hnorm_g]
  linarith

private theorem card_ballFinset_three_le_cube {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (hd : 2 ≤ Fintype.card D) (v₀ : V) :
    #(ballFinset G {v₀} 3) ≤ Fintype.card D ^ 3 := by
  classical
  have hL0 : #(layerFinset G {v₀} 0) = 1 := by rw [layerFinset, ballFinset_zero, card_singleton]
  have hL1 : #(layerFinset G {v₀} 1) ≤ Fintype.card D := by
    have hsub : layerFinset G {v₀} 1 ⊆ univ.image (G.neighbor v₀) := by
      intro w hw
      obtain ⟨i, hi⟩ := exists_neighbor_in_prev_layer G {v₀} hw
      rw [layerFinset, ballFinset_zero, mem_singleton] at hi
      refine mem_image.mpr ⟨(G.rot (w, i)).2, mem_univ _, ?_⟩
      rw [← hi]; exact G.neighbor_neighbor_rot w i
    exact (card_le_card hsub).trans (card_image_le.trans (by simp only [card_univ, le_rfl]))
  have hL2 : #(layerFinset G {v₀} 2) ≤ (Fintype.card D - 1) * Fintype.card D :=
    (card_layer_succ_le_mul G {v₀} 1 (by omega)).trans (Nat.mul_le_mul_left _ hL1)
  have hL3 :
      #(layerFinset G {v₀} 3) ≤ (Fintype.card D - 1) * ((Fintype.card D - 1) * Fintype.card D) :=
    (card_layer_succ_le_mul G {v₀} 2 (by omega)).trans (Nat.mul_le_mul_left _ hL2)
  have h1 : #(ballFinset G {v₀} 3) = ∑ j ∈ range 4, #(layerFinset G {v₀} j) := by
    rw [← biUnion_layerFinset G {v₀} 3, card_biUnion]
    intro _ _ _ _ hne; exact layerFinset_disjoint G {v₀} hne
  rw [h1, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, hL0]
  set dn := Fintype.card D
  have hpoly : 1 + dn + (dn - 1) * dn + (dn - 1) * ((dn - 1) * dn) ≤ dn ^ 3 := by
    obtain ⟨q, hq⟩ : ∃ q, dn = q + 2 := ⟨dn - 2, by omega⟩
    rw [hq, show q + 2 - 1 = q + 1 by omega]; nlinarith
  omega

/-- Unconditionally discharges `1 ≤ |D| * G.spectralExpansion ^ 2` for every `|D|`-regular
multigraph with `2 ≤ |D|` and `|D| ^ 3 < |V|`. -/
theorem one_le_card_mul_spectralExpansion_sq {V D : Type*} [Fintype V] [Fintype D] [Nonempty D]
    (G : RotationMap V D) (hd : 2 ≤ Fintype.card D)
    (hcard : Fintype.card D ^ 3 < Fintype.card V) :
    1 ≤ (Fintype.card D : ℝ) * G.spectralExpansion ^ 2 := by
  classical
  have hVpos_nat : 0 < Fintype.card V := by
    have : 0 < Fintype.card D ^ 3 := by positivity
    omega
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hVpos_nat
  have hB3_card : #(ballFinset G {v₀} 3) < Fintype.card V :=
    (card_ballFinset_three_le_cube G hd v₀).trans_lt hcard
  have hex_v₁ : ∃ v₁ : V, v₁ ∉ ballFinset G {v₀} 3 := by
    by_contra hno; push Not at hno
    have := card_le_card (show (univ : Finset V) ⊆ ballFinset G {v₀} 3 from fun v _ => hno v)
    rw [card_univ] at this; omega
  obtain ⟨v₁, hv₁⟩ := hex_v₁
  have hdisj21 : Disjoint (ballFinset G {v₀} 2) (ballFinset G {v₁} 1) := by
    rw [Finset.disjoint_left]; intro x hx₀ hx₁
    obtain ⟨s, hs, hr₁⟩ := (mem_ballFinset G {v₁} 1 x).mp hx₁
    rw [mem_singleton.mp hs] at hr₁
    rcases hr₁ with rfl | ⟨u, i, hu, hui⟩
    · exact hv₁ (ballFinset_mono G {v₀} (by omega) hx₀)
    · rw [reachableIn_zero] at hu; subst hu
      have hv₁_in : v₁ ∈ ballFinset G {v₀} 3 := by
        rw [← G.neighbor_neighbor_rot v₁ i, hui]
        exact neighbor_mem_ballFinset_succ G {v₀} hx₀ (G.rot (v₁, i)).2
      exact hv₁ hv₁_in
  set d : ℝ := (Fintype.card D : ℝ)
  have hdpos : 0 < d := Nat.cast_pos.mpr (by omega)
  let g₀ : V → ℝ := fun v =>
    if v = v₀ then Real.sqrt d else if v ∈ ballFinset G {v₀} 1 then 1 else 0
  let g₁ : V → ℝ := fun v =>
    if v = v₁ then Real.sqrt d else if v ∈ ballFinset G {v₁} 1 then 1 else 0
  have hg₀_out {v : V} (hv : v ∉ ballFinset G {v₀} 1) : g₀ v = 0 := by
    have hne : v ≠ v₀ := fun heq => hv (heq ▸ (mem_ballFinset G {v₀} 1 v₀).mpr
      ⟨v₀, mem_singleton_self v₀, reachableIn_refl G 1 v₀⟩)
    simp only [g₀, hne, hv, ↓reduceIte]
  have hg₁_out {v : V} (hv : v ∉ ballFinset G {v₁} 1) : g₁ v = 0 := by
    have hne : v ≠ v₁ := fun heq => hv (heq ▸ (mem_ballFinset G {v₁} 1 v₁).mpr
      ⟨v₁, mem_singleton_self v₁, reachableIn_refl G 1 v₁⟩)
    simp only [g₁, hne, hv, ↓reduceIte]
  have hlam2 : Real.sqrt d ≤ d * G.secondEigenvalue :=
    secondEigenvalue_ge_of_disjoint_test_funcs G hVpos_nat (by omega) g₀ g₁ (Real.sqrt d)
      (lt_of_lt_of_le (by simp only [g₁, ↓reduceIte, Real.sqrt_pos.mpr hdpos])
        (single_le_sum (fun v _ => by dsimp only [g₁]; split_ifs <;> positivity) (mem_univ v₁)))
      (lt_of_lt_of_le (by simp only [g₀, ↓reduceIte, Real.sq_sqrt hdpos.le]; exact hdpos)
        (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ v₀)))
      (fun v => by
        by_cases hv : v ∈ ballFinset G {v₀} 1
        · rw [hg₁_out (Finset.disjoint_left.mp hdisj21 (ballFinset_mono G {v₀} (by omega) hv)),
            mul_zero]
        · rw [hg₀_out hv, zero_mul])
      (fun v i => by
        by_cases hv : v ∈ ballFinset G {v₀} 1
        · rw [hg₁_out (Finset.disjoint_left.mp hdisj21 (neighbor_mem_ballFinset_succ G {v₀} hv i)),
            mul_zero]
        · rw [hg₀_out hv, zero_mul])
      (fun v i => by
        by_cases hni : G.neighbor v i ∈ ballFinset G {v₀} 1
        · have hv_in : v ∈ ballFinset G {v₀} 2 := by
            rw [← G.neighbor_neighbor_rot v i]
            exact neighbor_mem_ballFinset_succ G {v₀} hni (G.rot (v, i)).2
          rw [hg₁_out (Finset.disjoint_left.mp hdisj21 hv_in), zero_mul]
        · rw [hg₀_out hni, mul_zero])
      (single_star_quad_ge G v₀) (single_star_quad_ge G v₁)
  have hlam : Real.sqrt d ≤ d * G.spectralExpansion :=
    hlam2.trans (mul_le_mul_of_nonneg_left G.secondEigenvalue_le_spectralExpansion hdpos.le)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg d) hlam 2
  rw [Real.sq_sqrt hdpos.le, mul_pow] at hsq
  have hsq' : d * 1 ≤ d * (d * G.spectralExpansion ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left hsq' hdpos

end Cslib.RotationMap
