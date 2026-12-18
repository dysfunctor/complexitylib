/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Flow
import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Sparse boards for coupled flows

A random bounded-outdegree map joins every two large sets. After deleting a small
set of vertices, the union of the small components is still small, leaving a
connected core. These cores are nested under further deletions.

## Main results

* `sparse_board` supplies the connected regions and a linear total edge bound.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {d : ℕ}

private theorem map_bound (hd : 0 < d) :
    (96 * d).choose (16 * d) * (96 * d).choose (80 * d) * (80 * d) ^ (96 * (16 * d)) <
      (96 * d) ^ (96 * (16 * d)) := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _)))
  have step : 2 * 2 * (80 * d) ^ 16 < (96 * d) ^ 16 := by
    rw [mul_pow, mul_pow, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hd _)
  rw [show 96 * (16 * d) = 16 * (96 * d) by omega, pow_mul _ 16, pow_mul _ 16,
    ← mul_pow, ← mul_pow]
  exact Nat.pow_lt_pow_left (n := 96 * d) step (by omega)

private abbrev Node (d : ℕ) := Fin (96 * d)

/-- An invariant on the undeleted vertices, represented by its true set. -/
private def Stable (G : Node d → Node d → Prop) (S A : Finset (Node d)) : Prop :=
  Disjoint A S ∧ ∀ x y, x ∉ S → y ∉ S → G x y → (x ∈ A ↔ y ∈ A)

open scoped Classical in
private theorem digraph (hd : 0 < d) :
    ∃ (G : Node d → Node d → Prop) (z : Node d), (∀ x, G x z) ∧
      (∀ S A, Stable G S A → 16 * d ≤ #A → 80 * d < #A + #S) ∧
      (∀ i, #{j : Node d | G i j} ≤ 97) := by
  obtain ⟨f, hf⟩ := Cslib.Bipartite.exists_bipartite_expander (96 * d) (96 * d)
    96 (16 * d) (80 * d) (by omega) (map_bound hd)
  let z : Node d := ⟨0, by omega⟩
  let G (x y : Node d) := y = z ∨ y ∈ univ.image (f x)
  refine ⟨G, z, fun _ => .inl rfl, ?_, ?_⟩
  · intro S A h ha
    have sub : (A.biUnion fun i => univ.image (f i)) ⊆ A ∪ S := by
      intro j hj
      obtain ⟨i, hi, he⟩ := mem_biUnion.mp hj
      by_cases hj : j ∈ S
      · exact mem_union_right _ hj
      exact mem_union_left _ ((h.2 i j (disjoint_left.mp h.1 hi) hj (.inr he)).mp hi)
    exact (hf A ha).trans_le ((card_le_card sub).trans (card_union_le _ _))
  · intro i
    have le : #(univ.image (f i)) ≤ 96 := card_image_le.trans (by simp)
    have sub : univ.filter (G i) ⊆ insert z (univ.image (f i)) :=
      fun _ hj => mem_insert.mpr (mem_filter.mp hj).2
    convert (card_le_card sub).trans
      ((card_insert_le z _).trans (Nat.add_le_add_right le 1)) using 3

variable {G : Node d → Node d → Prop} {S T : Finset (Node d)}

open scoped Classical in
/-- Removing every small invariant set discards precisely the small components. -/
private noncomputable def giant (G : Node d → Node d → Prop) (S : Finset (Node d)) :=
  univ.filter fun i => i ∉ S ∧ ∀ A, Stable G S A → i ∈ A → 16 * d ≤ #A

private theorem mem_giant {i : Node d} :
    i ∈ giant G S ↔ i ∉ S ∧ ∀ A, Stable G S A → i ∈ A → 16 * d ≤ #A := by
  simp [giant]

private theorem giant_stable : Stable G S (giant G S) := by
  refine ⟨disjoint_left.mpr fun _ h => (mem_giant.mp h).1, ?_⟩
  intro i j hi hj e
  simp only [mem_giant, hi, hj, not_false_eq_true, true_and]
  exact ⟨fun h A ha hj' => h A ha ((ha.2 i j hi hj e).mpr hj'),
    fun h A ha hi' => h A ha ((ha.2 i j hi hj e).mp hi')⟩

private theorem giant_mono (h : S ⊆ T) : giant G T ⊆ giant G S := by
  intro i hi
  obtain ⟨hn, hu⟩ := mem_giant.mp hi
  refine mem_giant.mpr ⟨fun x => hn (h x), fun A ha hA => ?_⟩
  refine (hu (A \ T) ⟨sdiff_disjoint, ?_⟩ (mem_sdiff.mpr ⟨hA, hn⟩)).trans
    (card_le_card sdiff_subset)
  intro x y hx hy e
  simpa only [mem_sdiff, hx, hy, not_false_eq_true, and_true] using
    ha.2 x y (fun h' => hx (h h')) (fun h' => hy (h h')) e

private theorem giant_full {z : Node d} (hz : ∀ i, G i z) : giant G ∅ = univ := by
  ext i
  refine iff_of_true (mem_giant.mpr ⟨notMem_empty _, ?_⟩) (mem_univ _)
  intro A ha hi
  have full : A = univ := by
    refine eq_univ_of_forall fun j => ?_
    have atZ (u) := ha.2 u z (notMem_empty _) (notMem_empty _) (hz u)
    exact (atZ j).mpr ((atZ i).mp hi)
  rw [full, card_univ, Fintype.card_fin]
  omega

variable (expand : ∀ S A, Stable G S A → 16 * d ≤ #A → 80 * d < #A + #S)

include expand in
private theorem giant_big (hs : #S < 16 * d) : 2 * (96 * d) < 3 * #(giant G S) := by
  classical
  let small := univ.filter fun A => Stable G S A ∧ #A < 16 * d
  have ne : small.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _,
    ⟨disjoint_empty_left _, by simp⟩, by rw [card_empty]; omega⟩⟩
  obtain ⟨A, hA, maxA⟩ := exists_max_image small card ne
  obtain ⟨ha, lt⟩ := (mem_filter.mp hA).2
  have sub : univ \ (A ∪ S) ⊆ giant G S := by
    intro i hi
    have hn := (mem_sdiff.mp hi).2
    refine mem_giant.mpr ⟨fun h => hn (mem_union_right A h), ?_⟩
    intro B hb hiB
    by_contra! hB
    have hab : Stable G S (A ∪ B) := by
      refine ⟨disjoint_union_left.mpr ⟨ha.1, hb.1⟩, ?_⟩
      intro x y hx hy e
      simp only [mem_union, ha.2 x y hx hy e, hb.2 x y hx hy e]
    have lt' : #(A ∪ B) < 16 * d := by
      by_contra! h
      have := card_union_le A B
      have := expand S _ hab h
      omega
    have eq := eq_of_subset_of_card_le subset_union_left
      (maxA (A ∪ B) (mem_filter.mpr ⟨mem_univ _, hab, lt'⟩))
    exact hn (mem_union_left _ (eq.symm ▸ mem_union_right A hiB : i ∈ A))
  have le := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at le
  have := card_union_le A S
  omega

include expand in
private theorem giant_conn (hs : #S < 16 * d) (P : Node d → Prop)
    (fwd : ∀ i j, i ∈ giant G S → j ∈ giant G S → G i j → P i → P j)
    (rev : ∀ i j, i ∈ giant G S → j ∈ giant G S → G i j → P j → P i)
    (x y : Node d) (hx : x ∈ giant G S) (hy : y ∈ giant G S) (hp : P x) : P y := by
  classical
  have stab : Stable G S (giant G S) := giant_stable
  have bound (Q : Node d → Prop) [DecidablePred Q]
      (step : ∀ i j, i ∈ giant G S → j ∈ giant G S → G i j → (Q i ↔ Q j))
      (i) (hi : i ∈ giant G S) (hq : Q i) : 80 * d < #((giant G S).filter Q) + #S := by
    have h : Stable G S ((giant G S).filter Q) := by
      refine ⟨Disjoint.mono_left (filter_subset _ _) stab.1, ?_⟩
      intro i j h₁ h₂ e
      have he := stab.2 i j h₁ h₂ e
      rw [mem_filter, mem_filter, he]
      exact and_congr_right fun hj => step i j (he.mpr hj) hj e
    exact expand S _ h ((mem_giant.mp hi).2 _ h (mem_filter.mpr ⟨hi, hq⟩))
  by_contra hn
  have step i j hi hj e := Iff.intro (fwd i j hi hj e) (rev i j hi hj e)
  have le := bound P step x hx hp
  have le' := bound (fun i => ¬ P i) (fun i j hi hj e => not_congr (step i j hi hj e)) y hy hn
  have h := card_filter_add_card_filter_not (s := giant G S) P
  have u := card_le_univ (giant G S)
  rw [Fintype.card_fin] at u
  omega

open scoped Classical in
/-- Original construction. A sparse board has a connected region of more than
two thirds of its vertices after fewer than `16 * d` deletions. -/
public theorem sparse_board (d : ℕ) (hd : 0 < d) :
    ∃ L : Board, L.size = 96 * d ∧ L.cap = 16 * d ∧
      (∑ i : V L, #{j : V L | L.edge i j}) ≤ 10000 * d := by
  obtain ⟨G, _, star, h, deg⟩ := digraph hd
  let L : Board := {
    size := 96 * d
    cap := 16 * d
    pos := by omega
    edge := G
    core := giant G
    full := giant_full star
    away := fun _ _ hi => (mem_giant.mp hi).1
    mono := fun _ _ => giant_mono
    big := fun _ hs => giant_big h hs
    conn := fun _ hs => giant_conn h hs }
  refine ⟨L, rfl, rfl, ?_⟩
  change (∑ i : Node d, #{j : Node d | G i j}) ≤ _
  refine (sum_le_sum (fun i _ => deg i)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  omega

end Cslib.Logic.PL.CoupledFlow
