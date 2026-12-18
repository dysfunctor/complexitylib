/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.KServer.DoubleCoverageTree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Concrete witnesses for Chrobak–Larmore Double Coverage on trees

Non-vacuous client checks using ordinary `import`s (exercising only the public API of
`CslibFrontier.DataStructure.KServer.DoubleCoverageTree`):

1. Full `SimpleGraph.IsTree` proof for the non-line 4-vertex star `star3` (`K_{1, 3}`, center `0`,
   leaves `1, 2, 3`), together with concrete distance and `pairSum` checks.
2. Unit-edge instantiation of `doubleCoverageTree_optimal_ratio` (`k = 3`, additive constant `6`),
   plus unit-weight agreement via `NatMetric.ofWeightedTree_one_dist`.
3. Non-uniform positive-integer weighted instantiation (`w(0, 1) = 1`, `w(0, 2) = 3`,
   `w(0, 3) = 7`, giving leaf-to-leaf distances `4, 8, 10` and `pairSum / 2 = 22`) of
   `doubleCoverageWeightedTree_optimal_ratio`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.KServerDoubleCoverageTree

open Cslib.DataStructure.Online Cslib.DataStructure.KServer SimpleGraph

/-! ### 1. The non-line star tree `K_{1, 3}` -/

/-- The 4-vertex star graph `K_{1, 3}` with center `0` and three leaves `1, 2, 3`. -/
private def star3 : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

private theorem star3_adj_zero {v : Fin 4} (hv : v ≠ 0) : star3.Adj 0 v :=
  Or.inl ⟨rfl, hv⟩

private theorem star3_isTree : star3.IsTree := by
  have hreach0 : ∀ v : Fin 4, star3.Reachable v 0 := fun v => by
    by_cases hv : v = 0
    · exact hv ▸ Reachable.refl v
    · exact (star3_adj_zero hv).symm.reachable
  have hconn : star3.Connected :=
    { preconnected := fun u v => (hreach0 u).trans (hreach0 v).symm
      nonempty := ⟨0⟩ }
  have hacyc : star3.IsAcyclic := by
    intro v c hc
    have hex_nz : ∃ m ∈ c.support, m ≠ 0 := by
      by_cases hv : v = 0
      · refine ⟨c.snd, ?_, ?_⟩
        · have h1 : c.getVert 1 = c.snd := by cases c <;> rfl
          exact h1 ▸ c.getVert_mem_support 1
        · have hadj : star3.Adj 0 c.snd := hv ▸ c.adj_snd hc.not_nil
          rcases hadj with ⟨_, hne⟩ | ⟨_, hne⟩
          · exact hne
          · exact absurd rfl hne
      · exact ⟨v, c.start_mem_support, hv⟩
    obtain ⟨m, hm, hm0⟩ := hex_nz
    set c' := c.rotate m hm
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hm).2 hc
    have adj_eq_zero : ∀ y, star3.Adj m y → y = 0 := fun y hy => by
      rcases hy with ⟨hm', _⟩ | ⟨hy0, _⟩
      · exact absurd hm' hm0
      · exact hy0
    have hsnd0 : c'.snd = 0 := adj_eq_zero _ (c'.adj_snd hc'.not_nil)
    have hpen0 : c'.penultimate = 0 := by
      have hrev : ¬ c'.reverse.Nil := by simpa only [Walk.nil_reverse] using hc'.not_nil
      exact adj_eq_zero _ (by simpa only [Walk.snd_reverse] using c'.reverse.adj_snd hrev)
    exact hc'.snd_ne_penultimate (hsnd0.trans hpen0.symm)
  exact ⟨hconn, hacyc⟩

-- `star3` is genuinely non-line: center `0` has three distinct mutually non-adjacent neighbors.
example : star3.Adj 0 1 ∧ star3.Adj 0 2 ∧ star3.Adj 0 3 ∧
    ¬ star3.Adj 1 2 ∧ ¬ star3.Adj 1 3 ∧ ¬ star3.Adj 2 3 := by
  simp only [star3]
  decide

private theorem star3_leaves_isPath {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (Walk.cons (star3_adj_zero ha).symm (Walk.cons (star3_adj_zero hb) .nil) :
      star3.Walk a b).IsPath := by
  refine Walk.IsPath.mk' ?_
  simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_eq_true, and_true]
  exact ⟨⟨ha, hab⟩, hb.symm⟩

private theorem star3_dist_leaves {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    star3.dist a b = 2 :=
  (path_length_eq_dist_of_isTree star3_isTree (star3_leaves_isPath ha hb hab)).symm

/-! ### 2. Unit-edge `star3`: exact `pairSum / 2 = 6` and `3`-optimality -/

example :
    (doubleCoverageTree star3 star3_isTree 2).IsCompetitiveFrom ![1, 2, 3] 3 6 ∧
      (let P := problem (NatMetric.ofTree star3 star3_isTree) 3
       ∀ (A : DetStrategy P) (b : Nat), ∃ reqs offStates,
         P.ValidSchedule ![1, 2, 3] reqs offStates ∧
         5 * P.scheduleCost ![1, 2, 3] reqs offStates + b < 2 * A.cost ![1, 2, 3] reqs) := by
  have hpair : pairSum (NatMetric.ofTree star3 star3_isTree) (![1, 2, 3] : Fin 3 → Fin 4) / 2 =
      6 := by
    unfold pairSum
    simp only [NatMetric.ofTree_dist, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, SimpleGraph.dist_self]
    rw [star3_dist_leaves (by decide) (by decide) (by decide),
      star3_dist_leaves (by decide) (by decide) (by decide),
      star3_dist_leaves (by decide) (by decide) (by decide),
      star3_dist_leaves (by decide) (by decide) (by decide),
      star3_dist_leaves (by decide) (by decide) (by decide),
      star3_dist_leaves (by decide) (by decide) (by decide)]
    decide
  rw [← hpair]
  obtain ⟨hupper, hlower⟩ :=
    doubleCoverageTree_optimal_ratio star3 star3_isTree
      (n := 2) (s₀ := ![1, 2, 3]) (z := 0) (by decide) (by decide)
  exact ⟨hupper, fun A b => hlower A (p := 5) (q := 2) (by decide) b⟩

-- Unit weights recover the unweighted `star3` distance `d(1, 3) = 2`.
example :
    (NatMetric.ofWeightedTree star3 star3_isTree (fun _ _ => 1) (fun _ _ _ => rfl)
      (fun _ _ _ => Nat.zero_lt_one)).dist 1 3 = 2 := by
  rw [NatMetric.ofWeightedTree_one_dist]
  exact star3_dist_leaves (by decide) (by decide) (by decide)

/-! ### 3. Non-uniformly weighted star tree `K_{1, 3}` with edge weights `(1, 3, 7)` -/

/-- Branch weight function on `star3`: `w(0, 1) = 1`, `w(0, 2) = 3`, `w(0, 3) = 7`. -/
private def star3Weight (u v : Fin 4) : Nat :=
  let branch : Fin 4 → Nat := ![0, 1, 3, 7]
  branch u + branch v

private theorem star3Weight_symm (u v : Fin 4) (_ : star3.Adj u v) :
    star3Weight u v = star3Weight v u :=
  Nat.add_comm _ _

private theorem star3Weight_pos (u v : Fin 4) (h : star3.Adj u v) : 0 < star3Weight u v := by
  fin_cases u <;> fin_cases v <;> simp_all [star3, star3Weight]

private theorem star3Weight_dist_leaves {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    weightedTreeDist star3 star3_isTree star3Weight a b =
      star3Weight a 0 + star3Weight 0 b := by
  rw [weightedTreeDist_eq_of_isPath star3 star3_isTree star3Weight
    (star3_leaves_isPath ha hb hab)]
  simp only [treeWalkWeight, Nat.add_zero]

-- Concrete weighted distances: `d(0, 3) = 7` and leaf-to-leaf `d(1, 3) = 8`, `d(2, 3) = 10`.
example :
    (NatMetric.ofWeightedTree star3 star3_isTree star3Weight star3Weight_symm star3Weight_pos).dist
        0 3 = 7 ∧
    (NatMetric.ofWeightedTree star3 star3_isTree star3Weight star3Weight_symm star3Weight_pos).dist
        1 3 = 8 ∧
    (NatMetric.ofWeightedTree star3 star3_isTree star3Weight star3Weight_symm star3Weight_pos).dist
        2 3 = 10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [NatMetric.ofWeightedTree_dist_of_adj star3 star3_isTree star3Weight star3Weight_symm
      star3Weight_pos (star3_adj_zero (by decide))]
    decide
  · rw [NatMetric.ofWeightedTree_dist, star3Weight_dist_leaves (by decide) (by decide) (by decide)]
    decide
  · rw [NatMetric.ofWeightedTree_dist, star3Weight_dist_leaves (by decide) (by decide) (by decide)]
    decide

-- Weighted `star3` (`w = (1, 3, 7)`): exact `pairSum / 2 = 4 + 8 + 10 = 22` and `3`-optimality.
example :
    (doubleCoverageWeightedTree star3 star3_isTree star3Weight star3Weight_symm star3Weight_pos
        2).IsCompetitiveFrom ![1, 2, 3] 3 22 ∧
      (let P := problem (NatMetric.ofWeightedTree star3 star3_isTree star3Weight
          star3Weight_symm star3Weight_pos) 3
       ∀ (A : DetStrategy P) (b : Nat), ∃ reqs offStates,
         P.ValidSchedule ![1, 2, 3] reqs offStates ∧
         5 * P.scheduleCost ![1, 2, 3] reqs offStates + b < 2 * A.cost ![1, 2, 3] reqs) := by
  have hpair : pairSum (NatMetric.ofWeightedTree star3 star3_isTree star3Weight star3Weight_symm
      star3Weight_pos) (![1, 2, 3] : Fin 3 → Fin 4) / 2 = 22 := by
    unfold pairSum
    simp only [NatMetric.ofWeightedTree_dist, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hself : ∀ x : Fin 4, weightedTreeDist star3 star3_isTree star3Weight x x = 0 := fun x =>
      (NatMetric.ofWeightedTree star3 star3_isTree star3Weight star3Weight_symm
        star3Weight_pos).dist_self x
    rw [hself 1, hself 2, hself 3,
      star3Weight_dist_leaves (by decide) (by decide) (by decide),
      star3Weight_dist_leaves (by decide) (by decide) (by decide),
      star3Weight_dist_leaves (by decide) (by decide) (by decide),
      star3Weight_dist_leaves (by decide) (by decide) (by decide),
      star3Weight_dist_leaves (by decide) (by decide) (by decide),
      star3Weight_dist_leaves (by decide) (by decide) (by decide)]
    decide
  rw [← hpair]
  obtain ⟨hupper, hlower⟩ :=
    doubleCoverageWeightedTree_optimal_ratio star3 star3_isTree star3Weight star3Weight_symm
      star3Weight_pos (n := 2) (s₀ := ![1, 2, 3]) (z := 0) (by decide) (by decide)
  exact ⟨hupper, fun A b => hlower A (p := 5) (q := 2) (by decide) b⟩

end CslibFrontierTests.KServerDoubleCoverageTree
