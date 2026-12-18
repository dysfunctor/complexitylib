/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.KServer.LowerBound
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Double Coverage is `k`-competitive on trees

This file formalizes the theorem of [Chrobak and Larmore, *An Optimal On-Line Algorithm for $K$
Servers on Trees*][ChrobakLarmore1991] (see also [Borodin and El-Yaniv, *Online Computation and
Competitive Analysis*][BorodinElYaniv1998]): the Double Coverage algorithm for `k` servers is
`k`-competitive on arbitrary trees (`SimpleGraph.IsTree`), both with unit edge lengths
(`NatMetric.ofTree`, `doubleCoverageTree`) and with arbitrary positive integer edge weights
(`NatMetric.ofWeightedTree`, `doubleCoverageWeightedTree`). Paired with the general lower bound
of `CslibFrontier.DataStructure.KServer.LowerBound`, this settles the exact deterministic
competitive ratio `k` on every weighted tree with at least `k + 1` vertices.

## Algorithm and potential analysis

1. **Unit-edge trees (`doubleCoverageTree`).** Fix a tree `T : SimpleGraph V` (`hT : T.IsTree`)
   with shortest-path metric `NatMetric.ofTree T hT`. Given a configuration `s : Fin (n + 1) → V`
   and a request `r : V`, a server `i` is *active* (`activeServers`) if `s i ≠ r` and no other
   server `j` lies on the unique path `[r, s i]` strictly closer to `r` (breaking ties at a shared
   vertex by smallest server index). In one unit step (`dcTreeUnitStep`), every active server
   moves one edge along its unique path toward `r`, while inactive servers stay put. Iterating
   `min_i dist (s i) r` unit steps (`dcTreeStep`) brings an active server onto `r`.

   For the doubled potential `2 * Φ = 2 * k * matchCost + pairSum` (reusing `KServer.matchCost`
   and `KServer.pairSum` from `Basic.lean`), a single unit step with `q ≥ 1` active servers moves
   total distance `q`, increases `matchCost` by at most `q - 2` (by uncrossing an optimal matching
   onto the unique active server on `[r, s a₀]`), and changes `pairSum` by exactly
   `-2 * q * (q - 1) + 2 * (k - q) * (2 - q) = 4 * k - 2 * k * q - 2 * q`, giving the exact
   cancellation `2 * q + 2 * k * (q - 2) + (4 * k - 2 * k * q - 2 * q) = 0`.

2. **Positive-integer weighted trees (`NatMetric.ofWeightedTree`, `doubleCoverageWeightedTree`).**
   For a tree `T` equipped with symmetric positive integer edge weights `w : V → V → ℕ`, the
   weighted tree distance `weightedTreeDist` sums edge weights along the unique `T`-path.
   Subdividing each edge `{u, v}` into a path of `w u v` unit edges yields an auxiliary unit-edge
   tree `T_sub` into which `(V, weightedTreeDist)` embeds isometrically. As in Chrobak–Larmore
   (1991), `doubleCoverageWeightedTree` runs `doubleCoverageTree` on virtual servers in `T_sub`
   while maintaining real servers exclusively on original vertices `V` via lazy simulation,
   achieving the same `k`-competitive bound with additive constant `pairSum s₀ / 2`.

## Main definitions

* `Cslib.DataStructure.KServer.NatMetric.ofTree`: shortest-path `NatMetric` of a tree.
* `Cslib.DataStructure.KServer.treePath`, `Cslib.DataStructure.KServer.treeBetween`,
  `Cslib.DataStructure.KServer.treeStep`: unique tree paths, geodesic betweenness, and single-edge
  step toward a target vertex.
* `Cslib.DataStructure.KServer.activeServers`, `Cslib.DataStructure.KServer.dcTreeUnitStep`,
  `Cslib.DataStructure.KServer.dcTreeStep`, `Cslib.DataStructure.KServer.doubleCoverageTree`:
  Double Coverage on arbitrary unit-edge trees.
* `Cslib.DataStructure.KServer.treeWalkWeight`, `Cslib.DataStructure.KServer.weightedTreeDist`,
  `Cslib.DataStructure.KServer.NatMetric.ofWeightedTree`: weighted tree `NatMetric`.
* `Cslib.DataStructure.KServer.doubleCoverageWeightedTree`: lazy Double Coverage on positive-
  integer weighted trees with real servers residing on original vertices `V`.

## Main results

* `Cslib.DataStructure.KServer.dcTreeStep_amortized_offline`: doubled amortized step inequality on
  trees.
* `Cslib.DataStructure.KServer.doubleCoverageTree_cost_le`,
  `Cslib.DataStructure.KServer.doubleCoverageTree_isCompetitiveFrom`: **Chrobak–Larmore (1991)**
  `k`-competitiveness on unit-edge trees.
* `Cslib.DataStructure.KServer.doubleCoverageWeightedTree_cost_le`,
  `Cslib.DataStructure.KServer.doubleCoverageWeightedTree_isCompetitiveFrom`: **Chrobak–Larmore
  (1991)** `k`-competitiveness on arbitrary positive-integer weighted trees.
* `Cslib.DataStructure.KServer.doubleCoverageTree_optimal_ratio`,
  `Cslib.DataStructure.KServer.doubleCoverageWeightedTree_optimal_ratio`: exact optimality of
  competitive ratio `k` paired with `Cslib.DataStructure.KServer.exists_ratio_violation`.

## References

* [M. Chrobak and L. L. Larmore, *An Optimal On-Line Algorithm for $K$ Servers on
  Trees*][ChrobakLarmore1991]
* [A. Borodin and R. El-Yaniv, *Online Computation and Competitive Analysis*][BorodinElYaniv1998]
* [M. S. Manasse, L. A. McGeoch and D. D. Sleator, *Competitive algorithms for server
  problems*][ManasseMcGeochSleator1990]
-/

public section

namespace Cslib.DataStructure.KServer

open Cslib.DataStructure.Online
open SimpleGraph

/-! ### Tree metric and geodesic primitives -/

section TreeGeodesics

variable {V : Type}

/-- The shortest-path `NatMetric` induced by a tree `T : SimpleGraph V`. -/
@[expose]
noncomputable def NatMetric.ofTree (T : SimpleGraph V) (hT : T.IsTree) : NatMetric V where
  dist := T.dist
  dist_self _ := SimpleGraph.dist_self
  eq_of_dist_eq_zero h := hT.connected.dist_eq_zero_iff.1 h
  dist_comm _ _ := SimpleGraph.dist_comm
  dist_triangle _ _ _ := hT.connected.dist_triangle

@[simp]
theorem NatMetric.ofTree_dist (T : SimpleGraph V) (hT : T.IsTree) (u v : V) :
    (NatMetric.ofTree T hT).dist u v = T.dist u v :=
  rfl

variable {T : SimpleGraph V}

/-- The unique simple path between `u` and `v` in a tree `T`. -/
noncomputable def treePath (hT : T.IsTree) (u v : V) : T.Walk u v :=
  (hT.connected.exists_path_of_dist u v).choose

theorem treePath_isPath (hT : T.IsTree) (u v : V) : (treePath hT u v).IsPath :=
  (hT.connected.exists_path_of_dist u v).choose_spec.1

theorem treePath_length (hT : T.IsTree) (u v : V) : (treePath hT u v).length = T.dist u v :=
  (hT.connected.exists_path_of_dist u v).choose_spec.2

theorem treePath_eq_of_isPath (hT : T.IsTree) {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    p = treePath hT u v :=
  Subtype.mk.inj <|
    (hT.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ ⟨treePath hT u v, treePath_isPath hT u v⟩

theorem path_length_eq_dist_of_isTree (hT : T.IsTree) {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    p.length = T.dist u v := by
  rw [treePath_eq_of_isPath hT hp, treePath_length]

private theorem treePath_self (hT : T.IsTree) (u : V) : treePath hT u u = .nil :=
  (treePath_eq_of_isPath hT Walk.IsPath.nil).symm

/-- Geodesic betweenness in a tree: `u` lies on the unique path from `r` to `x`. -/
@[expose]
def treeBetween (T : SimpleGraph V) (r u x : V) : Prop :=
  T.dist r x = T.dist r u + T.dist u x

theorem treeBetween_iff_mem_support (hT : T.IsTree) {r u x : V} :
    treeBetween T r u x ↔ u ∈ (treePath hT r x).support := by
  constructor
  · intro hbtw
    set p := (treePath hT r u).append (treePath hT u x)
    have hlen : p.length = T.dist r x := by
      rw [Walk.length_append, treePath_length, treePath_length, hbtw]
    have hp : p.IsPath := p.isPath_of_length_eq_dist hlen
    rw [← treePath_eq_of_isPath hT hp]
    exact (Walk.mem_support_append_iff _ _).2 (Or.inl (treePath hT r u).end_mem_support)
  · intro hmem
    obtain ⟨p₀, p₁, hp₀, hp₁, happ⟩ := (treePath_isPath hT r x).mem_support_iff_exists_append.1 hmem
    have hlen : (treePath hT r x).length = p₀.length + p₁.length := by
      rw [happ, Walk.length_append]
    rw [treePath_length, path_length_eq_dist_of_isTree hT hp₀,
      path_length_eq_dist_of_isTree hT hp₁] at hlen
    exact hlen

private theorem treeBetween_refl_right (T : SimpleGraph V) (r x : V) : treeBetween T r x x := by
  simp only [treeBetween, SimpleGraph.dist_self, Nat.add_zero]

theorem treeBetween_trans (hT : T.IsTree) {r u v w : V}
    (h1 : treeBetween T r u v) (h2 : treeBetween T r v w) : treeBetween T r u w := by
  rw [treeBetween_iff_mem_support hT] at h1 h2 ⊢
  obtain ⟨p₀, p₁, hp₀, _, happ⟩ := (treePath_isPath hT r w).mem_support_iff_exists_append.1 h2
  rw [happ]
  rw [← treePath_eq_of_isPath hT hp₀] at h1
  exact (Walk.mem_support_append_iff _ _).2 (Or.inl h1)

theorem treeBetween_total_of_mem (hT : T.IsTree) {r u v x : V}
    (hu : treeBetween T r u x) (hv : treeBetween T r v x) :
    treeBetween T r u v ∨ treeBetween T r v u := by
  rw [treeBetween_iff_mem_support hT] at hu hv
  obtain ⟨p₀, p₁, hp₀, hp₁, happ⟩ := (treePath_isPath hT r x).mem_support_iff_exists_append.1 hv
  rw [happ] at hu
  rcases (Walk.mem_support_append_iff _ _).1 hu with hu₀ | hu₁
  · left
    rw [treeBetween_iff_mem_support hT, ← treePath_eq_of_isPath hT hp₀]
    exact hu₀
  · right
    obtain ⟨q₀, q₁, hq₀, _, hqapp⟩ := hp₁.mem_support_iff_exists_append.1 hu₁
    have hsub : (p₀.append q₀).IsPath := by
      have hp : ((p₀.append q₀).append q₁).IsPath := by
        rw [← Walk.append_assoc, ← hqapp, ← happ]
        exact treePath_isPath hT r x
      exact Walk.IsPath.of_append_left hp
    rw [treeBetween_iff_mem_support hT, ← treePath_eq_of_isPath hT hsub]
    exact (Walk.mem_support_append_iff _ _).2 (Or.inl p₀.end_mem_support)

/-- Step one edge from `u` toward `r` along the unique path in `T` (fixes `r`). -/
noncomputable def treeStep (hT : T.IsTree) (r u : V) : V :=
  (treePath hT u r).snd

theorem adj_treeStep (hT : T.IsTree) {r u : V} (hur : u ≠ r) :
    T.Adj u (treeStep hT r u) := by
  have hne : ¬ (treePath hT u r).Nil := fun h => hur (Walk.Nil.eq h)
  exact (treePath hT u r).adj_snd hne

theorem dist_treeStep_root (hT : T.IsTree) {r u : V} (hur : u ≠ r) :
    T.dist (treeStep hT r u) r + 1 = T.dist u r := by
  have hne : ¬ (treePath hT u r).Nil := fun h => hur (Walk.Nil.eq h)
  have htail_path : (treePath hT u r).tail.IsPath := (treePath_isPath hT u r).tail
  have hlen : (treePath hT u r).tail.length + 1 = (treePath hT u r).length :=
    (treePath hT u r).length_tail_add_one hne
  rw [path_length_eq_dist_of_isTree hT htail_path, treePath_length] at hlen
  exact hlen

private theorem treeStep_eq_of_adj_dist (hT : T.IsTree) {r u w : V} (hadj : T.Adj u w)
    (hd : T.dist w r + 1 = T.dist u r) : w = treeStep hT r u := by
  have hbtw : treeBetween T u w r := by
    unfold treeBetween
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj]
    omega
  have hmem : w ∈ (treePath hT u r).support := (treeBetween_iff_mem_support hT).1 hbtw
  exact hT.isAcyclic.eq_snd_of_adj_start (treePath_isPath hT u r) hadj hmem

private theorem treeStep_eq_of_adj_dist_root (hT : T.IsTree) {root u v : V} (hadj : T.Adj u v)
    (hdist : T.dist root u = T.dist root v + 1) : v = treeStep hT root u := by
  have hc1 : T.dist v root = T.dist root v := SimpleGraph.dist_comm
  have hc2 : T.dist u root = T.dist root u := SimpleGraph.dist_comm
  exact treeStep_eq_of_adj_dist hT hadj (by omega)

private theorem treeBetween_treeStep (hT : T.IsTree) {r u : V} (hur : u ≠ r) :
    treeBetween T r (treeStep hT r u) u := by
  unfold treeBetween
  have h1 := dist_treeStep_root hT hur
  have h2 := SimpleGraph.dist_eq_one_iff_adj.2 (adj_treeStep hT hur).symm
  have hc1 : T.dist r (treeStep hT r u) = T.dist (treeStep hT r u) r := SimpleGraph.dist_comm
  have hc2 : T.dist r u = T.dist u r := SimpleGraph.dist_comm
  omega

/-- Stepping `u` toward `r` moves `1` unit farther from every vertex in `u`'s subtree away from
`r`. -/
theorem dist_treeStep_of_between (hT : T.IsTree) {r u x : V} (hur : u ≠ r)
    (hbtw : treeBetween T r u x) :
    T.dist (treeStep hT r u) x = T.dist u x + 1 := by
  have hp_btw : treeBetween T r (treeStep hT r u) x :=
    treeBetween_trans hT (treeBetween_treeStep hT hur) hbtw
  have hd : T.dist r (treeStep hT r u) + 1 = T.dist r u := by
    have hc1 : T.dist r (treeStep hT r u) = T.dist (treeStep hT r u) r := SimpleGraph.dist_comm
    have hc2 : T.dist r u = T.dist u r := SimpleGraph.dist_comm
    have h1 := dist_treeStep_root hT hur
    omega
  unfold treeBetween at hbtw hp_btw
  omega

/-- Stepping `u` toward `r` moves `1` unit closer to every vertex outside `u`'s subtree. -/
theorem dist_treeStep_of_not_between (hT : T.IsTree) {r u x : V} (hur : u ≠ r)
    (hnot : ¬ treeBetween T r u x) :
    T.dist (treeStep hT r u) x + 1 = T.dist u x := by
  classical
  set p := treeStep hT r u
  have hadj : T.Adj u p := adj_treeStep hT hur
  have hcp : T.dist p x = T.dist x p := SimpleGraph.dist_comm
  have hcu : T.dist u x = T.dist x u := SimpleGraph.dist_comm
  rcases hT.dist_eq_dist_add_one_of_adj x hadj with hdec | hinc
  · omega
  · exfalso
    have hu_px : treeBetween T p u x := by
      unfold treeBetween
      have hpu : T.dist p u = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hadj.symm
      omega
    have hp_ru : p ∈ (treePath hT r u).support :=
      (treeBetween_iff_mem_support hT).1 (treeBetween_treeStep hT hur)
    set w := (treePath hT r x).append (treePath hT x u)
    have hbp : w.bypass = treePath hT r u := treePath_eq_of_isPath hT w.bypass_isPath
    have hp_w : p ∈ w.support :=
      Walk.support_bypass_subset_support w (hbp.symm ▸ hp_ru)
    rcases (Walk.mem_support_append_iff _ _).1 hp_w with hp_rx | hp_xu
    · have hp_btw : treeBetween T r p x := (treeBetween_iff_mem_support hT).2 hp_rx
      have hu_btw : treeBetween T r u x := by
        unfold treeBetween at hp_btw hu_px ⊢
        have hc1 : T.dist r p = T.dist p r := SimpleGraph.dist_comm
        have hc2 : T.dist r u = T.dist u r := SimpleGraph.dist_comm
        have h1 : T.dist p r + 1 = T.dist u r := dist_treeStep_root hT hur
        have hpu : T.dist p u = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hadj.symm
        omega
      exact hnot hu_btw
    · have hp_btw_xu : treeBetween T x p u := (treeBetween_iff_mem_support hT).2 hp_xu
      unfold treeBetween at hp_btw_xu
      have hpu : T.dist p u = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hadj.symm
      omega

/-- Stepping two incomparable non-root vertices toward `r` lowers their distance by `2`. -/
theorem dist_treeStep_treeStep (hT : T.IsTree) {r u v : V} (hur : u ≠ r) (hvr : v ≠ r)
    (huv : ¬ treeBetween T r u v) (hvu : ¬ treeBetween T r v u) :
    T.dist (treeStep hT r u) (treeStep hT r v) + 2 = T.dist u v := by
  have h1 : T.dist (treeStep hT r u) v + 1 = T.dist u v :=
    dist_treeStep_of_not_between hT hur huv
  have hvp : ¬ treeBetween T r v (treeStep hT r u) := fun h =>
    hvu (treeBetween_trans hT h (treeBetween_treeStep hT hur))
  have h2 : T.dist (treeStep hT r v) (treeStep hT r u) + 1 = T.dist v (treeStep hT r u) :=
    dist_treeStep_of_not_between hT hvr hvp
  have hc1 : T.dist (treeStep hT r u) (treeStep hT r v) =
      T.dist (treeStep hT r v) (treeStep hT r u) := SimpleGraph.dist_comm
  have hc2 : T.dist v (treeStep hT r u) = T.dist (treeStep hT r u) v := SimpleGraph.dist_comm
  omega

end TreeGeodesics

/-! ### Double Coverage on unit-edge trees -/

section UnitTreeDC

variable {V : Type}

/-- Server `j` blocks server `i` with respect to request `r` if `s j` lies on `[r, s i]` and is
either strictly closer to `r` or coincides with `s i` with a smaller label. -/
private def treeBlocks (T : SimpleGraph V) (r : V) {k : Nat} (s : Fin k → V) (j i : Fin k) :
    Prop :=
  treeBetween T r (s j) (s i) ∧ (s j ≠ s i ∨ j < i)

/-- The active (unobstructed) servers for configuration `s` and request `r`. -/
noncomputable def activeServers (T : SimpleGraph V) {k : Nat} (s : Fin k → V) (r : V) :
    Finset (Fin k) :=
  open Classical in
  Finset.univ.filter fun i => s i ≠ r ∧ ¬ ∃ j, treeBlocks T r s j i

private theorem mem_activeServers_iff {T : SimpleGraph V} {k : Nat} {s : Fin k → V} {r : V}
    {i : Fin k} :
    i ∈ activeServers T s r ↔ s i ≠ r ∧ ¬ ∃ j, treeBlocks T r s j i := by
  classical
  simp only [activeServers, Finset.mem_filter, Finset.mem_univ, true_and]

/-- When no server sits on `r`, every server `j` has an active server on `[r, s j]`. -/
private theorem exists_active_between {T : SimpleGraph V} (hT : T.IsTree) {k : Nat}
    {s : Fin k → V} {r : V} (huncov : ∀ a, s a ≠ r) (j : Fin k) :
    ∃ i ∈ activeServers T s r, treeBetween T r (s i) (s j) := by
  classical
  set C := Finset.univ.filter fun a : Fin k => treeBetween T r (s a) (s j)
  have hjC : j ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ j, treeBetween_refl_right T r (s j)⟩
  obtain ⟨i, hiC, hmin⟩ :=
    Finset.exists_min_image C (fun a : Fin k => T.dist r (s a) * k + a.val) ⟨j, hjC⟩
  have hi_btw : treeBetween T r (s i) (s j) := (Finset.mem_filter.1 hiC).2
  refine ⟨i, mem_activeServers_iff.2 ⟨huncov i, ?_⟩, hi_btw⟩
  rintro ⟨a, ha_btw, ha_lt⟩
  have haC : a ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ a, treeBetween_trans hT ha_btw hi_btw⟩
  have hle := hmin a haC
  rcases ha_lt with hne | hidx
  · have hpos : 0 < T.dist (s a) (s i) := hT.connected.pos_dist_of_ne hne
    have hlt_dist : T.dist r (s a) < T.dist r (s i) := by
      unfold treeBetween at ha_btw
      omega
    have ha_val : a.val < k := a.isLt
    have hmul : T.dist r (s a) * k + k ≤ T.dist r (s i) * k := by
      calc T.dist r (s a) * k + k = (T.dist r (s a) + 1) * k := by ring
        _ ≤ T.dist r (s i) * k := Nat.mul_le_mul_right k hlt_dist
    omega
  · have hle_dist : T.dist r (s a) ≤ T.dist r (s i) := by
      unfold treeBetween at ha_btw
      omega
    have hmul : T.dist r (s a) * k ≤ T.dist r (s i) * k := Nat.mul_le_mul_right k hle_dist
    have hlt_val : a.val < i.val := hidx
    omega

/-- Two active servers with one between `r` and the other must coincide. -/
private theorem active_eq_of_between {T : SimpleGraph V} {k : Nat}
    {s : Fin k → V} {r : V} {i₁ i₂ : Fin k}
    (h1 : i₁ ∈ activeServers T s r) (h2 : i₂ ∈ activeServers T s r)
    (h12 : treeBetween T r (s i₁) (s i₂)) : i₁ = i₂ := by
  have hno1 := (mem_activeServers_iff.1 h1).2
  have hno2 := (mem_activeServers_iff.1 h2).2
  by_cases heq : s i₁ = s i₂
  · have h21 : treeBetween T r (s i₂) (s i₁) := heq ▸ treeBetween_refl_right T r (s i₂)
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd ⟨i₁, h12, Or.inr hlt⟩ hno2
    · rfl
    · exact absurd ⟨i₂, h21, Or.inr hgt⟩ hno1
  · exact absurd ⟨i₁, h12, Or.inl heq⟩ hno2

/-- At most one active server lies on `[r, s j]`. -/
private theorem active_unique_between {T : SimpleGraph V} (hT : T.IsTree) {k : Nat}
    {s : Fin k → V} {r : V} {i₁ i₂ j : Fin k}
    (h1 : i₁ ∈ activeServers T s r) (h2 : i₂ ∈ activeServers T s r)
    (hb1 : treeBetween T r (s i₁) (s j)) (hb2 : treeBetween T r (s i₂) (s j)) :
    i₁ = i₂ := by
  rcases treeBetween_total_of_mem hT hb1 hb2 with h12 | h21
  · exact active_eq_of_between h1 h2 h12
  · exact (active_eq_of_between h2 h1 h21).symm

/-- Distinct active servers are pairwise incomparable with respect to `treeBetween T r`. -/
private theorem active_not_between {T : SimpleGraph V} (hT : T.IsTree) {k : Nat}
    {s : Fin k → V} {r : V} {i₁ i₂ : Fin k}
    (h1 : i₁ ∈ activeServers T s r) (h2 : i₂ ∈ activeServers T s r) (hne : i₁ ≠ i₂) :
    ¬ treeBetween T r (s i₁) (s i₂) := fun hb =>
  hne (active_unique_between hT h1 h2 hb (treeBetween_refl_right T r (s i₂)))

/-- One discrete unit step of Double Coverage on a tree: if `r` is already covered, do nothing;
otherwise move every active server one edge toward `r`. -/
noncomputable def dcTreeUnitStep (T : SimpleGraph V) (hT : T.IsTree) {k : Nat}
    (s : Fin k → V) (r : V) : Fin k → V :=
  open Classical in
  if ∃ i, s i = r then s
  else fun i => if i ∈ activeServers T s r then treeStep hT r (s i) else s i

private theorem moveCost_dcTreeUnitStep {T : SimpleGraph V} (hT : T.IsTree) {k : Nat}
    {s : Fin k → V} {r : V} (huncov : ∀ a, s a ≠ r) :
    moveCost (NatMetric.ofTree T hT) s (dcTreeUnitStep T hT s r) =
      (activeServers T s r).card := by
  classical
  have hnc : ¬ ∃ i, s i = r := fun ⟨i, hi⟩ => huncov i hi
  unfold moveCost dcTreeUnitStep
  simp only [hnc, ↓reduceIte, NatMetric.ofTree_dist]
  have hterm : ∀ i : Fin k,
      T.dist (s i) (if i ∈ activeServers T s r then treeStep hT r (s i) else s i) =
        if i ∈ activeServers T s r then 1 else 0 := fun i => by
    by_cases hi : i ∈ activeServers T s r
    · rw [ite_eq_left hi, ite_eq_left hi,
        SimpleGraph.dist_eq_one_iff_adj.2 (adj_treeStep hT (huncov i))]
    · rw [ite_eq_right hi, ite_eq_right hi, SimpleGraph.dist_self]
  simp_rw [hterm]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]

private theorem matchCostAlong_eq_add_erase {T : SimpleGraph V} (hT : T.IsTree) {k : Nat}
    (s o : Fin k → V) (τ : Equiv.Perm (Fin k)) (i₀ : Fin k) :
    matchCostAlong (NatMetric.ofTree T hT) s o τ =
      T.dist (s i₀) (o (τ i₀)) + ∑ i ∈ Finset.univ.erase i₀, T.dist (s i) (o (τ i)) := by
  unfold matchCostAlong
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  rfl

private theorem matchCost_dcTreeUnitStep_le {T : SimpleGraph V} (hT : T.IsTree) {k : Nat}
    {s o : Fin k → V} {r : V} (huncov : ∀ a, s a ≠ r) (ho : ∃ j, o j = r) :
    matchCost (NatMetric.ofTree T hT) (dcTreeUnitStep T hT s r) o + 2 ≤
      matchCost (NatMetric.ofTree T hT) s o + (activeServers T s r).card := by
  classical
  set M := NatMetric.ofTree T hT
  set A := activeServers T s r
  set s' := dcTreeUnitStep T hT s r
  have hnc : ¬ ∃ i, s i = r := fun ⟨i, hi⟩ => huncov i hi
  have hs' : ∀ i, s' i = if i ∈ A then treeStep hT r (s i) else s i := fun i => by
    simp only [s', dcTreeUnitStep, hnc, ↓reduceIte, A]
  obtain ⟨σ, hσ⟩ := exists_matchCost_eq M s o
  obtain ⟨j, hj⟩ := ho
  set a₀ := σ.symm j
  have ha₀ : o (σ a₀) = r := by simp only [a₀, Equiv.apply_symm_apply, hj]
  obtain ⟨i₀, hi₀A, hi₀btw⟩ := exists_active_between hT huncov a₀
  set τ := σ * Equiv.swap a₀ i₀
  have hτi₀ : o (τ i₀) = r := by simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_right, ha₀]
  have hτ : matchCostAlong M s o τ ≤ matchCost M s o :=
    hσ.symm ▸ matchCostAlong_swap_le M s o σ (ha₀ ▸ hi₀btw)
  have hi₀_dec : T.dist (s' i₀) (o (τ i₀)) + 1 = T.dist (s i₀) (o (τ i₀)) := by
    rw [hs' i₀, ite_eq_left (hi₀A : i₀ ∈ A), hτi₀]
    exact dist_treeStep_root hT (huncov i₀)
  have hother : ∀ i ∈ Finset.univ.erase i₀,
      T.dist (s' i) (o (τ i)) ≤ T.dist (s i) (o (τ i)) + if i ∈ A then 1 else 0 := by
    intro i _
    rw [hs' i]
    by_cases hiA : i ∈ A
    · rw [ite_eq_left hiA, ite_eq_left hiA]
      have htri := hT.connected.dist_triangle (u := treeStep hT r (s i)) (v := s i) (w := o (τ i))
      have h1 : T.dist (treeStep hT r (s i)) (s i) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.2 (adj_treeStep hT (huncov i)).symm
      omega
    · rw [ite_eq_right hiA, ite_eq_right hiA, Nat.add_zero]
  have hsum_er : ∑ i ∈ Finset.univ.erase i₀, T.dist (s' i) (o (τ i)) ≤
      (∑ i ∈ Finset.univ.erase i₀, T.dist (s i) (o (τ i))) + (A.card - 1) := by
    have hle := Finset.sum_le_sum hother
    rw [Finset.sum_add_distrib] at hle
    have hcard : ∑ i ∈ Finset.univ.erase i₀, (if i ∈ A then 1 else 0) = A.card - 1 := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : (Finset.univ.erase i₀).filter (· ∈ A) = A.erase i₀ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      rw [hfilt, Finset.card_erase_of_mem (hi₀A : i₀ ∈ A)]
    rwa [hcard] at hle
  have hApos : 1 ≤ A.card := Finset.card_pos.2 ⟨i₀, hi₀A⟩
  have hmatch_le : matchCost M s' o ≤ matchCostAlong M s' o τ := matchCost_le M s' o τ
  have hsplit' : matchCostAlong M s' o τ =
      T.dist (s' i₀) (o (τ i₀)) + ∑ i ∈ Finset.univ.erase i₀, T.dist (s' i) (o (τ i)) :=
    matchCostAlong_eq_add_erase hT s' o τ i₀
  have hsplit : matchCostAlong M s o τ =
      T.dist (s i₀) (o (τ i₀)) + ∑ i ∈ Finset.univ.erase i₀, T.dist (s i) (o (τ i)) :=
    matchCostAlong_eq_add_erase hT s o τ i₀
  omega

private theorem pairSum_dcTreeUnitStep_active_active {T : SimpleGraph V} (hT : T.IsTree) {k : Nat}
    {s : Fin k → V} {r : V} (huncov : ∀ a, s a ≠ r) :
    let A := activeServers T s r
    let s' := dcTreeUnitStep T hT s r
    ∑ i ∈ A, ∑ j ∈ A, ((T.dist (s' i) (s' j) : Int) - (T.dist (s i) (s j) : Int)) =
      -2 * (A.card : Int) * ((A.card : Int) - 1) := by
  classical
  intro A s'
  have hnc : ¬ ∃ i, s i = r := fun ⟨i, hi⟩ => huncov i hi
  have hs' : ∀ i, s' i = if i ∈ A then treeStep hT r (s i) else s i := fun i => by
    simp only [s', dcTreeUnitStep, hnc, ↓reduceIte, A]
  have hrow : ∀ i ∈ A,
      ∑ j ∈ A, ((T.dist (s' i) (s' j) : Int) - (T.dist (s i) (s j) : Int)) =
        -2 * ((A.card : Int) - 1) := by
    intro i hi
    have hterm : ∀ j ∈ A.erase i,
        ((T.dist (s' i) (s' j) : Int) - (T.dist (s i) (s j) : Int)) = -2 := by
      intro j hj
      have hjA : j ∈ A := Finset.mem_of_mem_erase hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have h2 := dist_treeStep_treeStep hT (huncov i) (huncov j)
        (active_not_between hT hi hjA hji.symm) (active_not_between hT hjA hi hji)
      simp only [hs' i, hs' j, ite_eq_left hi, ite_eq_left hjA]
      omega
    have hpos : 1 ≤ A.card := Finset.card_pos.2 ⟨i, hi⟩
    rw [← Finset.add_sum_erase _ _ hi, Finset.sum_congr rfl hterm, SimpleGraph.dist_self,
      SimpleGraph.dist_self]
    sum_ring [Finset.card_erase_of_mem hi, Nat.cast_sub hpos]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
  ring

private theorem pairSum_dcTreeUnitStep_inactive_active {T : SimpleGraph V} (hT : T.IsTree)
    {k : Nat} {s : Fin k → V} {r : V} (huncov : ∀ a, s a ≠ r) :
    let A := activeServers T s r
    let s' := dcTreeUnitStep T hT s r
    ∑ j ∈ Aᶜ, ∑ i ∈ A, ((T.dist (s' i) (s' j) : Int) - (T.dist (s i) (s j) : Int)) =
      ((k : Int) - (A.card : Int)) * (2 - (A.card : Int)) := by
  classical
  intro A s'
  have hnc : ¬ ∃ i, s i = r := fun ⟨i, hi⟩ => huncov i hi
  have hs' : ∀ i, s' i = if i ∈ A then treeStep hT r (s i) else s i := fun i => by
    simp only [s', dcTreeUnitStep, hnc, ↓reduceIte, A]
  have hcol : ∀ j ∈ Aᶜ,
      ∑ i ∈ A, ((T.dist (s' i) (s' j) : Int) - (T.dist (s i) (s j) : Int)) = 2 - (A.card : Int) :=
    by
      intro j hj
      have hjA : j ∉ A := Finset.mem_compl.1 hj
      obtain ⟨i₀, hi₀A, hi₀btw⟩ := exists_active_between hT huncov j
      have hi₀A' : i₀ ∈ A := hi₀A
      have hterm_i₀ : ((T.dist (s' i₀) (s' j) : Int) - (T.dist (s i₀) (s j) : Int)) = 1 := by
        have h1 := dist_treeStep_of_between hT (huncov i₀) hi₀btw
        simp only [hs' i₀, hs' j, ite_eq_left hi₀A', ite_eq_right hjA]
        omega
      have hterm_er : ∀ i ∈ A.erase i₀,
          ((T.dist (s' i) (s' j) : Int) - (T.dist (s i) (s j) : Int)) = -1 := by
        intro i hi
        have hiA : i ∈ A := Finset.mem_of_mem_erase hi
        have hii₀ : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have hnot : ¬ treeBetween T r (s i) (s j) := fun hb =>
          hii₀ (active_unique_between hT hiA hi₀A hb hi₀btw)
        have h1 := dist_treeStep_of_not_between hT (huncov i) hnot
        simp only [hs' i, hs' j, ite_eq_left hiA, ite_eq_right hjA]
        omega
      have hpos : 1 ≤ A.card := Finset.card_pos.2 ⟨i₀, hi₀A'⟩
      rw [← Finset.add_sum_erase _ _ hi₀A', hterm_i₀, Finset.sum_congr rfl hterm_er]
      sum_ring [Finset.card_erase_of_mem hi₀A', Nat.cast_sub hpos]
  rw [Finset.sum_congr rfl hcol, Finset.sum_const, nsmul_eq_mul, Finset.card_compl,
    Fintype.card_fin]
  have hle : A.card ≤ k := by
    calc A.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ A
      _ = k := Fintype.card_fin k
  rw [Nat.cast_sub hle]

private theorem sum_fin_split_compl {k : Nat} (A : Finset (Fin k)) (g : Fin k → Fin k → Int) :
    ∑ i : Fin k, ∑ j : Fin k, g i j =
      (∑ i ∈ A, ∑ j ∈ A, g i j) + (∑ i ∈ A, ∑ j ∈ Aᶜ, g i j) +
        (∑ i ∈ Aᶜ, ∑ j ∈ A, g i j) + (∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, g i j) := by
  have houter : ∀ f : Fin k → Int, ∑ i : Fin k, f i = (∑ i ∈ A, f i) + (∑ i ∈ Aᶜ, f i) :=
    fun f => (Finset.sum_add_sum_compl A f).symm
  rw [houter]
  sum_ring [houter]

/-- Exact change in `pairSum` under one unit step of Double Coverage on a tree:
`Δ(pairSum) = 4 * k - 2 * k * q - 2 * q`, where `q = (activeServers T s r).card`. -/
private theorem pairSum_dcTreeUnitStep_sub {T : SimpleGraph V} (hT : T.IsTree) {k : Nat}
    {s : Fin k → V} {r : V} (huncov : ∀ a, s a ≠ r) :
    let q : Int := (activeServers T s r).card
    (pairSum (NatMetric.ofTree T hT) (dcTreeUnitStep T hT s r) : Int) -
        (pairSum (NatMetric.ofTree T hT) s : Int) =
      4 * (k : Int) - 2 * (k : Int) * q - 2 * q := by
  classical
  set A := activeServers T s r
  set s' := dcTreeUnitStep T hT s r
  have hnc : ¬ ∃ i, s i = r := fun ⟨i, hi⟩ => huncov i hi
  have hs' : ∀ i, s' i = if i ∈ A then treeStep hT r (s i) else s i := fun i => by
    simp only [s', dcTreeUnitStep, hnc, ↓reduceIte, A]
  set g : Fin k → Fin k → Int := fun i j =>
    (T.dist (s' i) (s' j) : Int) - (T.dist (s i) (s j) : Int)
  have hdiff : (pairSum (NatMetric.ofTree T hT) s' : Int) -
      (pairSum (NatMetric.ofTree T hT) s : Int) = ∑ i : Fin k, ∑ j : Fin k, g i j := by
    simp only [pairSum, NatMetric.ofTree_dist, g, Nat.cast_sum, Finset.sum_sub_distrib]
  have hAA := pairSum_dcTreeUnitStep_active_active hT huncov
  have hAcA := pairSum_dcTreeUnitStep_inactive_active hT huncov
  have hAAc : ∑ i ∈ A, ∑ j ∈ Aᶜ, g i j = ((k : Int) - (A.card : Int)) * (2 - (A.card : Int)) := by
    rw [Finset.sum_comm]
    exact hAcA
  have hAcA_swap : ∑ i ∈ Aᶜ, ∑ j ∈ A, g i j =
      ((k : Int) - (A.card : Int)) * (2 - (A.card : Int)) := by
    have hsym : ∀ i j, g i j = g j i := fun i j => by
      have hc1 : T.dist (s' i) (s' j) = T.dist (s' j) (s' i) := SimpleGraph.dist_comm
      have hc2 : T.dist (s i) (s j) = T.dist (s j) (s i) := SimpleGraph.dist_comm
      simp only [g, hc1, hc2]
    calc ∑ i ∈ Aᶜ, ∑ j ∈ A, g i j = ∑ i ∈ Aᶜ, ∑ j ∈ A, g j i :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsym i j
      _ = ((k : Int) - (A.card : Int)) * (2 - (A.card : Int)) := hAcA
  have hAcAc : ∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, g i j = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    simp only [g, hs' i, hs' j, ite_eq_right (Finset.mem_compl.1 hi),
      ite_eq_right (Finset.mem_compl.1 hj), sub_self]
  dsimp only
  rw [hdiff, sum_fin_split_compl A g, hAA, hAAc, hAcA_swap, hAcAc]
  ring

/-- Single-unit-step doubled amortized inequality on a tree. -/
private theorem dcTreeUnitStep_amortized {T : SimpleGraph V} (hT : T.IsTree) {n : Nat}
    (s o : Fin (n + 1) → V) {r : V} (ho : ∃ j, o j = r) :
    2 * moveCost (NatMetric.ofTree T hT) s (dcTreeUnitStep T hT s r) +
        2 * (n + 1) * matchCost (NatMetric.ofTree T hT) (dcTreeUnitStep T hT s r) o +
          pairSum (NatMetric.ofTree T hT) (dcTreeUnitStep T hT s r) ≤
      2 * (n + 1) * matchCost (NatMetric.ofTree T hT) s o + pairSum (NatMetric.ofTree T hT) s := by
  classical
  by_cases hcov : ∃ i, s i = r
  · have hfix : dcTreeUnitStep T hT s r = s := by
      simp only [dcTreeUnitStep, hcov, ↓reduceIte]
    rw [hfix, moveCost_self, Nat.mul_zero, Nat.zero_add]
  · have huncov : ∀ a, s a ≠ r := fun a ha => hcov ⟨a, ha⟩
    have hmove := moveCost_dcTreeUnitStep hT huncov
    have hmatch := matchCost_dcTreeUnitStep_le hT huncov ho
    have hpair := pairSum_dcTreeUnitStep_sub hT huncov
    dsimp only at hpair
    zify at hmove hmatch ⊢
    push_cast at hpair
    nlinarith

/-- Iterate `dcTreeUnitStep` for `d` discrete unit rounds. -/
private noncomputable def dcTreeServeRounds (T : SimpleGraph V) (hT : T.IsTree) {n : Nat} :
    Nat → (Fin (n + 1) → V) → V → Fin (n + 1) → V
  | 0, s, _ => s
  | d + 1, s, r => dcTreeServeRounds T hT d (dcTreeUnitStep T hT s r) r

/-- Minimum distance from any server in `s` to `r`. -/
private noncomputable def minTreeDist (T : SimpleGraph V) {n : Nat} (s : Fin (n + 1) → V) (r : V) :
    Nat :=
  Finset.univ.inf' Finset.univ_nonempty fun i => T.dist (s i) r

private theorem minTreeDist_dcTreeUnitStep_le {T : SimpleGraph V} (hT : T.IsTree) {n : Nat}
    (s : Fin (n + 1) → V) (r : V) :
    minTreeDist T (dcTreeUnitStep T hT s r) r ≤ minTreeDist T s r - 1 := by
  classical
  by_cases hcov : ∃ i, s i = r
  · have hfix : dcTreeUnitStep T hT s r = s := by
      simp only [dcTreeUnitStep, hcov, ↓reduceIte]
    obtain ⟨i, hi⟩ := hcov
    have hzero : minTreeDist T s r = 0 := by
      refine Nat.eq_zero_of_le_zero ?_
      exact (Finset.inf'_le (f := fun j => T.dist (s j) r) (Finset.mem_univ i)).trans_eq
        (by rw [hi, SimpleGraph.dist_self])
    rw [hfix, hzero]
  · have huncov : ∀ a, s a ≠ r := fun a ha => hcov ⟨a, ha⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => T.dist (s i) r)
    obtain ⟨i, hiA, hibtw⟩ := exists_active_between hT huncov j
    have hle_j : T.dist (s i) r ≤ T.dist (s j) r := by
      have hc1 : T.dist (s i) r = T.dist r (s i) := SimpleGraph.dist_comm
      have hc2 : T.dist (s j) r = T.dist r (s j) := SimpleGraph.dist_comm
      unfold treeBetween at hibtw
      omega
    have hstep_i : dcTreeUnitStep T hT s r i = treeStep hT r (s i) := by
      simp only [dcTreeUnitStep, hcov, ↓reduceIte, hiA]
    have hdec : T.dist (treeStep hT r (s i)) r + 1 = T.dist (s i) r :=
      dist_treeStep_root hT (huncov i)
    have hle_inf : minTreeDist T (dcTreeUnitStep T hT s r) r ≤
        T.dist (dcTreeUnitStep T hT s r i) r :=
      Finset.inf'_le (f := fun a => T.dist (dcTreeUnitStep T hT s r a) r) (Finset.mem_univ i)
    change minTreeDist T s r = T.dist (s j) r at hj
    rw [hstep_i] at hle_inf
    omega

private theorem exists_dcTreeServeRounds_eq {T : SimpleGraph V} (hT : T.IsTree) {n : Nat}
    (d : Nat) :
    ∀ (s : Fin (n + 1) → V) (r : V), minTreeDist T s r ≤ d →
      ∃ i, dcTreeServeRounds T hT d s r i = r := by
  induction d with
  | zero =>
    intro s r h0
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a => T.dist (s a) r)
    have hdi : T.dist (s i) r = 0 := by
      change minTreeDist T s r = T.dist (s i) r at hi
      omega
    exact ⟨i, hT.connected.dist_eq_zero_iff.1 hdi⟩
  | succ d ih =>
    intro s r hle
    have hnext := minTreeDist_dcTreeUnitStep_le hT s r
    exact ih (dcTreeUnitStep T hT s r) r (by omega)

private theorem dcTreeServeRounds_amortized {T : SimpleGraph V} (hT : T.IsTree) {n : Nat}
    (d : Nat) (o : Fin (n + 1) → V) {r : V} (ho : ∃ j, o j = r) :
    ∀ (s : Fin (n + 1) → V),
      2 * moveCost (NatMetric.ofTree T hT) s (dcTreeServeRounds T hT d s r) +
          2 * (n + 1) * matchCost (NatMetric.ofTree T hT) (dcTreeServeRounds T hT d s r) o +
            pairSum (NatMetric.ofTree T hT) (dcTreeServeRounds T hT d s r) ≤
        2 * (n + 1) * matchCost (NatMetric.ofTree T hT) s o +
          pairSum (NatMetric.ofTree T hT) s := by
  induction d with
  | zero =>
    intro s
    simp only [dcTreeServeRounds, moveCost_self, Nat.mul_zero, Nat.zero_add, le_refl]
  | succ d ih =>
    intro s
    have h1 := dcTreeUnitStep_amortized hT s o ho
    have h2 := ih (dcTreeUnitStep T hT s r)
    have htri := moveCost_triangle (NatMetric.ofTree T hT) s (dcTreeUnitStep T hT s r)
      (dcTreeServeRounds T hT d (dcTreeUnitStep T hT s r) r)
    simp only [dcTreeServeRounds]
    omega

/-- Double Coverage step on a tree `T`: iterate unit steps until an active server reaches `r`. -/
noncomputable def dcTreeStep (T : SimpleGraph V) (hT : T.IsTree) {n : Nat}
    (s : Fin (n + 1) → V) (r : V) : Fin (n + 1) → V :=
  dcTreeServeRounds T hT (minTreeDist T s r) s r

/-- Double Coverage on a tree always serves the request `r`. -/
theorem exists_dcTreeStep_eq (T : SimpleGraph V) (hT : T.IsTree) {n : Nat}
    (s : Fin (n + 1) → V) (r : V) :
    ∃ i, dcTreeStep T hT s r i = r :=
  exists_dcTreeServeRounds_eq hT (minTreeDist T s r) s r (le_refl _)

/-- Doubled amortized step inequality when the offline configuration `o` already covers `r`. -/
theorem dcTreeStep_amortized (T : SimpleGraph V) (hT : T.IsTree) {n : Nat}
    (s o : Fin (n + 1) → V) {r : V} (ho : ∃ j, o j = r) :
    2 * moveCost (NatMetric.ofTree T hT) s (dcTreeStep T hT s r) +
        2 * (n + 1) * matchCost (NatMetric.ofTree T hT) (dcTreeStep T hT s r) o +
          pairSum (NatMetric.ofTree T hT) (dcTreeStep T hT s r) ≤
      2 * (n + 1) * matchCost (NatMetric.ofTree T hT) s o + pairSum (NatMetric.ofTree T hT) s :=
  dcTreeServeRounds_amortized hT (minTreeDist T s r) o ho s

/-- Doubled amortized step inequality on a tree against an offline move `o ↦ o'` serving `r`. -/
theorem dcTreeStep_amortized_offline (T : SimpleGraph V) (hT : T.IsTree) {n : Nat}
    (s o o' : Fin (n + 1) → V) {r : V} (ho' : ∃ j, o' j = r) :
    2 * moveCost (NatMetric.ofTree T hT) s (dcTreeStep T hT s r) +
        (2 * (n + 1) * matchCost (NatMetric.ofTree T hT) (dcTreeStep T hT s r) o' +
          pairSum (NatMetric.ofTree T hT) (dcTreeStep T hT s r)) ≤
      2 * (n + 1) * moveCost (NatMetric.ofTree T hT) o o' +
        (2 * (n + 1) * matchCost (NatMetric.ofTree T hT) s o +
          pairSum (NatMetric.ofTree T hT) s) := by
  have h1 := dcTreeStep_amortized T hT s o' ho'
  have h2 := Nat.mul_le_mul_left (2 * (n + 1))
    (matchCost_le_add_moveCost (NatMetric.ofTree T hT) s o o')
  generalize 2 * (n + 1) = K at h1 h2 ⊢
  nlinarith

/-- The Double Coverage `Online.DetStrategy` for `n + 1` servers on a tree `T`. -/
@[expose]
noncomputable def doubleCoverageTree (T : SimpleGraph V) (hT : T.IsTree) (n : Nat) :
    DetStrategy (problem (NatMetric.ofTree T hT) (n + 1)) where
  Mem := Fin (n + 1) → V
  ValidMem _ := True
  project s := s
  init s := s
  step s r := dcTreeStep T hT s r
  valid_init _ := ⟨trivial, rfl⟩
  valid_step r _ := ⟨trivial, exists_dcTreeStep_eq T hT _ r⟩

/-- Telescoped doubled potential bound for `doubleCoverageTree`. -/
theorem doubleCoverageTree_costFrom_le (T : SimpleGraph V) (hT : T.IsTree) {n : Nat}
    (s s_off : Fin (n + 1) → V) (reqs : List V) (offStates : List (Fin (n + 1) → V))
    (hv : (problem (NatMetric.ofTree T hT) (n + 1)).ValidSchedule s_off reqs offStates) :
    2 * (doubleCoverageTree T hT n).costFrom s reqs ≤
      2 * (n + 1) * (problem (NatMetric.ofTree T hT) (n + 1)).scheduleCost s_off reqs offStates +
        (2 * (n + 1) * matchCost (NatMetric.ofTree T hT) s s_off +
          pairSum (NatMetric.ofTree T hT) s) := by
  induction hv using
      Problem.ValidSchedule.induction (P := problem (NatMetric.ofTree T hT) (n + 1))
      generalizing s with
  | nil => exact (Nat.mul_zero 2).symm ▸ Nat.zero_le _
  | cons s_off r rs o' os hstep _ ih =>
    have hih := ih (dcTreeStep T hT s r)
    have hamort := dcTreeStep_amortized_offline T hT s s_off o' hstep
    change 2 * (moveCost (NatMetric.ofTree T hT) s (dcTreeStep T hT s r) +
        (doubleCoverageTree T hT n).costFrom (dcTreeStep T hT s r) rs) ≤
      2 * (n + 1) * (moveCost (NatMetric.ofTree T hT) s_off o' +
        (problem (NatMetric.ofTree T hT) (n + 1)).scheduleCost o' rs os) + _
    generalize 2 * (n + 1) = K at hih hamort ⊢
    rw [Nat.mul_add, Nat.mul_add]
    omega

/-- **Chrobak–Larmore (1991), arbitrary offline start.** With `k = n + 1` servers on a tree `T`,
Double Coverage from `s₀` costs at most `k` times any valid offline schedule from any `s_off`,
plus `k * matchCost s₀ s_off + pairSum s₀ / 2`. -/
theorem doubleCoverageTree_cost_le (T : SimpleGraph V) (hT : T.IsTree) {n : Nat}
    (s₀ s_off : Fin (n + 1) → V) (reqs : List V) (offStates : List (Fin (n + 1) → V))
    (hv : (problem (NatMetric.ofTree T hT) (n + 1)).ValidSchedule s_off reqs offStates) :
    (doubleCoverageTree T hT n).cost s₀ reqs ≤
      (n + 1) * (problem (NatMetric.ofTree T hT) (n + 1)).scheduleCost s_off reqs offStates +
        ((n + 1) * matchCost (NatMetric.ofTree T hT) s₀ s_off +
          pairSum (NatMetric.ofTree T hT) s₀ / 2) := by
  have h := doubleCoverageTree_costFrom_le T hT s₀ s_off reqs offStates hv
  rw [(doubleCoverageTree T hT n).cost_eq_costFrom trivial reqs]
  change (doubleCoverageTree T hT n).costFrom s₀ reqs ≤ _
  rw [Nat.mul_assoc 2 (n + 1), Nat.mul_assoc 2 (n + 1)] at h
  omega

/-- **Chrobak–Larmore (1991).** Double Coverage with `k = n + 1` servers on any tree `T` is
`k`-competitive from every initial configuration `s₀`, with additive constant
`pairSum (NatMetric.ofTree T hT) s₀ / 2`. -/
theorem doubleCoverageTree_isCompetitiveFrom (T : SimpleGraph V) (hT : T.IsTree) {n : Nat}
    (s₀ : Fin (n + 1) → V) :
    (doubleCoverageTree T hT n).IsCompetitiveFrom s₀ (n + 1)
      (pairSum (NatMetric.ofTree T hT) s₀ / 2) := by
  intro reqs offStates hv
  have h := doubleCoverageTree_cost_le T hT s₀ s₀ reqs offStates hv
  rwa [matchCost_self, Nat.mul_zero, Nat.zero_add] at h

end UnitTreeDC

/-! ### Positive-integer weighted trees via rooted edge subdivision -/

section WeightedTree

variable {V : Type}

/-- Sum of edge weights `w` along a walk `p` in a tree. -/
@[expose]
def treeWalkWeight {T : SimpleGraph V} (w : V → V → Nat) : ∀ {u v : V}, T.Walk u v → Nat
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ p => w a b + treeWalkWeight w p

/-- Shortest-path distance in a weighted tree `(T, w)`: total weight along the unique `T`-path. -/
noncomputable def weightedTreeDist (T : SimpleGraph V) (hT : T.IsTree) (w : V → V → Nat)
    (u v : V) : Nat :=
  treeWalkWeight w (treePath hT u v)

/-- The weighted tree distance equals `treeWalkWeight w p` for any simple `T`-path `p` from `u` to
`v`. -/
theorem weightedTreeDist_eq_of_isPath (T : SimpleGraph V) (hT : T.IsTree) (w : V → V → Nat)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    weightedTreeDist T hT w u v = treeWalkWeight w p := by
  rw [weightedTreeDist, ← treePath_eq_of_isPath hT hp]

/-- Number of subdivided vertices associated with `v` on its parent edge toward `root`. -/
private noncomputable def subdivSlots (T : SimpleGraph V) (hT : T.IsTree) (w : V → V → Nat)
    (root v : V) : Nat :=
  open Classical in
  if v = root then 1 else w v (treeStep hT root v)

private theorem subdivSlots_pos {T : SimpleGraph V} (hT : T.IsTree) {w : V → V → Nat}
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) (root v : V) :
    0 < subdivSlots T hT w root v := by
  classical
  unfold subdivSlots
  split_ifs with hvr
  · exact Nat.zero_lt_one
  · exact hw_pos v (treeStep hT root v) (adj_treeStep hT hvr)

/-- Vertex type of the edge-subdivided tree for `(T, w)` rooted at `root`. -/
private abbrev SubdivVert (T : SimpleGraph V) (hT : T.IsTree) (w : V → V → Nat) (root : V) :
    Type :=
  (v : V) × Fin (subdivSlots T hT w root v)

/-- Canonical isometric embedding of `V` into the subdivided tree vertices. -/
private noncomputable def subdivEmbed (T : SimpleGraph V) (hT : T.IsTree) {w : V → V → Nat}
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) (root : V) (v : V) :
    SubdivVert T hT w root :=
  ⟨v, ⟨0, subdivSlots_pos hT hw_pos root v⟩⟩

private theorem subdivEmbed_injective (T : SimpleGraph V) (hT : T.IsTree) {w : V → V → Nat}
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) (root : V) :
    Function.Injective (subdivEmbed T hT hw_pos root) := fun _ _ h =>
  congrArg Sigma.fst h

/-- Parent pointer in the subdivided tree toward `subdivEmbed root`. -/
private noncomputable def subdivParent (T : SimpleGraph V) (hT : T.IsTree) {w : V → V → Nat}
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) (root : V) :
    SubdivVert T hT w root → SubdivVert T hT w root := fun ⟨v, t⟩ =>
  open Classical in
  if h : t.val + 1 < subdivSlots T hT w root v then ⟨v, ⟨t.val + 1, h⟩⟩
  else if v = root then subdivEmbed T hT hw_pos root root
  else subdivEmbed T hT hw_pos root (treeStep hT root v)

/-- Depth in the subdivided tree measured to `subdivEmbed root`. -/
private noncomputable def subdivDepth (T : SimpleGraph V) (hT : T.IsTree) (w : V → V → Nat)
    (root : V) : SubdivVert T hT w root → Nat := fun ⟨v, t⟩ =>
  treeWalkWeight w (treePath hT v root) - t.val

private theorem treeWalkWeight_treePath_cons {T : SimpleGraph V} (hT : T.IsTree) (w : V → V → Nat)
    {r v : V} (hvr : v ≠ r) :
    treeWalkWeight w (treePath hT v r) =
      w v (treeStep hT r v) + treeWalkWeight w (treePath hT (treeStep hT r v) r) := by
  have hne : ¬ (treePath hT v r).Nil := fun h => hvr (Walk.Nil.eq h)
  cases hp : treePath hT v r with
  | nil => exact absurd (hp ▸ Walk.Nil.nil) hne
  | cons hadj q =>
    rename_i u'
    have hq_path : q.IsPath := by
      have hp' := treePath_isPath hT v r
      rw [hp] at hp'
      exact hp'.of_cons
    have hsnd : treeStep hT r v = u' := by
      simp only [treeStep, hp, Walk.snd_cons]
    have hq_eq : q = treePath hT u' r := treePath_eq_of_isPath hT hq_path
    rw [hsnd]
    simp only [treeWalkWeight, hq_eq]

private theorem subdivDepth_parent {T : SimpleGraph V} (hT : T.IsTree) {w : V → V → Nat}
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) (root : V) {x : SubdivVert T hT w root}
    (hx : x ≠ subdivEmbed T hT hw_pos root root) :
    subdivDepth T hT w root (subdivParent T hT hw_pos root x) + 1 =
      subdivDepth T hT w root x := by
  classical
  rcases x with ⟨v, t⟩
  have hvr : v ≠ root := by
    intro hv
    subst hv
    apply hx
    have hslots : subdivSlots T hT w v v = 1 := by simp only [subdivSlots, ↓reduceIte]
    have ht0 : t.val = 0 := by
      have := t.isLt
      omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext ht0))
  have hslots : subdivSlots T hT w root v = w v (treeStep hT root v) := by
    simp only [subdivSlots, hvr, ↓reduceIte]
  have hww := treeWalkWeight_treePath_cons hT w hvr
  have htlt : t.val < w v (treeStep hT root v) := hslots ▸ t.isLt
  dsimp only [subdivParent]
  by_cases hlt : t.val + 1 < subdivSlots T hT w root v
  · rw [dite_eq_left hlt]
    dsimp only [subdivDepth]
    omega
  · rw [dite_eq_right hlt, ite_eq_right hvr]
    dsimp only [subdivDepth, subdivEmbed]
    omega

/-- The edge-subdivided simple graph defined by `subdivParent`. -/
private noncomputable def subdivGraph (T : SimpleGraph V) (hT : T.IsTree) {w : V → V → Nat}
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) (root : V) :
    SimpleGraph (SubdivVert T hT w root) where
  Adj x y :=
    (x ≠ subdivEmbed T hT hw_pos root root ∧ subdivParent T hT hw_pos root x = y) ∨
      (y ≠ subdivEmbed T hT hw_pos root root ∧ subdivParent T hT hw_pos root y = x)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    have hnot : ¬ (x ≠ subdivEmbed T hT hw_pos root root ∧
        subdivParent T hT hw_pos root x = x) := fun ⟨hx, hpar⟩ => by
      have hdp := subdivDepth_parent hT hw_pos root hx
      rw [hpar] at hdp
      omega
    exact h.elim hnot hnot⟩

private theorem walk_getVert_one_eq_snd {W : Type} {G : SimpleGraph W} {u v : W}
    (p : G.Walk u v) : p.getVert 1 = p.snd := by
  cases p <;> rfl

private theorem subdivGraph_connected {T : SimpleGraph V} (hT : T.IsTree) {w : V → V → Nat}
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) (root : V) :
    (subdivGraph T hT hw_pos root).Connected := by
  classical
  set G := subdivGraph T hT hw_pos root
  set r₀ := subdivEmbed T hT hw_pos root root
  have hreach_root : ∀ d (x : SubdivVert T hT w root),
      subdivDepth T hT w root x ≤ d → G.Reachable x r₀ := by
    intro d
    induction d with
    | zero =>
      intro x hd0
      by_cases hxr : x = r₀
      · exact hxr ▸ Reachable.refl x
      · have := subdivDepth_parent hT hw_pos root hxr
        omega
    | succ d ih =>
      intro x hle
      by_cases hxr : x = r₀
      · exact hxr ▸ Reachable.refl x
      · have hadj : G.Adj x (subdivParent T hT hw_pos root x) := Or.inl ⟨hxr, rfl⟩
        have hdp := subdivDepth_parent hT hw_pos root hxr
        exact hadj.reachable.trans (ih _ (by omega))
  exact
    { preconnected := fun x y =>
        (hreach_root _ x (le_refl _)).trans (hreach_root _ y (le_refl _)).symm
      nonempty := ⟨r₀⟩ }

private theorem subdivGraph_isAcyclic {T : SimpleGraph V} (hT : T.IsTree) {w : V → V → Nat}
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) (root : V) :
    (subdivGraph T hT hw_pos root).IsAcyclic := by
  classical
  set G := subdivGraph T hT hw_pos root
  intro v c hc
  have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.2 c.start_mem_support⟩
  obtain ⟨m, hm_fin, hm_max⟩ :=
    Finset.exists_max_image c.support.toFinset (subdivDepth T hT w root) hne
  have hm : m ∈ c.support := List.mem_toFinset.1 hm_fin
  set c' := c.rotate m hm
  have hc' : c'.IsCycle := (Walk.isCycle_rotate hm).2 hc
  have hle_m : ∀ y ∈ c'.support, subdivDepth T hT w root y ≤ subdivDepth T hT w root m :=
    fun y hy => hm_max y (List.mem_toFinset.2 ((Walk.mem_support_rotate_iff c m hm).1 hy))
  have adj_eq_parent : ∀ y, G.Adj m y → subdivDepth T hT w root y ≤ subdivDepth T hT w root m →
      y = subdivParent T hT hw_pos root m := by
    intro y hadj hdy
    rcases hadj with ⟨_, hpar⟩ | ⟨hyr, hpar⟩
    · exact hpar.symm
    · have hdp := subdivDepth_parent hT hw_pos root hyr
      rw [hpar] at hdp
      omega
  have hsnd_mem : c'.snd ∈ c'.support := by
    rw [← walk_getVert_one_eq_snd]
    exact c'.getVert_mem_support 1
  have hpen_adj : G.Adj m c'.penultimate := by
    have hrev_not_nil : ¬ c'.reverse.Nil := by
      simpa only [Walk.nil_reverse] using hc'.not_nil
    simpa only [Walk.snd_reverse] using c'.reverse.adj_snd hrev_not_nil
  have hpen_mem : c'.penultimate ∈ c'.support := by
    simpa only [Walk.penultimate] using c'.getVert_mem_support (c'.length - 1)
  exact hc'.snd_ne_penultimate
    ((adj_eq_parent _ (c'.adj_snd hc'.not_nil) (hle_m _ hsnd_mem)).trans
      (adj_eq_parent _ hpen_adj (hle_m _ hpen_mem)).symm)

private theorem subdivGraph_isTree {T : SimpleGraph V} (hT : T.IsTree) {w : V → V → Nat}
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) (root : V) :
    (subdivGraph T hT hw_pos root).IsTree :=
  ⟨subdivGraph_connected hT hw_pos root, subdivGraph_isAcyclic hT hw_pos root⟩

/-- Walk climbing the subdivided edge from `⟨u, t⟩` up to `subdivEmbed (treeStep hT root u)`. -/
private noncomputable def upEdgeWalkFrom {T : SimpleGraph V} (hT : T.IsTree) {w : V → V → Nat}
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) (root u : V) (hur : u ≠ root) :
    ∀ (rem : Nat) (t : Fin (subdivSlots T hT w root u)),
      t.val + rem = subdivSlots T hT w root u →
      (subdivGraph T hT hw_pos root).Walk ⟨u, t⟩
        (subdivEmbed T hT hw_pos root (treeStep hT root u))
  | 0, t, hrem => absurd (by omega : subdivSlots T hT w root u ≤ t.val) (not_le_of_gt t.isLt)
  | 1, t, hrem => by
    have hne : (⟨u, t⟩ : SubdivVert T hT w root) ≠ subdivEmbed T hT hw_pos root root :=
      fun h => hur (congrArg Sigma.fst h)
    have hpar : subdivParent T hT hw_pos root ⟨u, t⟩ =
        subdivEmbed T hT hw_pos root (treeStep hT root u) := by
      classical
      dsimp only [subdivParent]
      rw [dite_eq_right (by omega), ite_eq_right hur]
    exact .cons (Or.inl ⟨hne, hpar⟩) .nil
  | rem + 2, t, hrem => by
    have hlt : t.val + 1 < subdivSlots T hT w root u := by omega
    have hne : (⟨u, t⟩ : SubdivVert T hT w root) ≠ subdivEmbed T hT hw_pos root root :=
      fun h => hur (congrArg Sigma.fst h)
    have hpar : subdivParent T hT hw_pos root ⟨u, t⟩ = ⟨u, ⟨t.val + 1, hlt⟩⟩ := by
      classical
      dsimp only [subdivParent]
      rw [dite_eq_left hlt]
    exact .cons (Or.inl ⟨hne, hpar⟩)
      (upEdgeWalkFrom hT hw_pos root u hur (rem + 1) ⟨t.val + 1, hlt⟩
        (show t.val + 1 + (rem + 1) = subdivSlots T hT w root u by omega))

private theorem upEdgeWalkFrom_spec {T : SimpleGraph V} (hT : T.IsTree) {w : V → V → Nat}
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) (root u : V) (hur : u ≠ root) :
    ∀ (rem : Nat) (t : Fin (subdivSlots T hT w root u))
      (hrem : t.val + rem = subdivSlots T hT w root u),
      (upEdgeWalkFrom hT hw_pos root u hur rem t hrem).length = rem ∧
      (upEdgeWalkFrom hT hw_pos root u hur rem t hrem).IsPath ∧
      ∀ x ∈ (upEdgeWalkFrom hT hw_pos root u hur rem t hrem).support,
        x = subdivEmbed T hT hw_pos root (treeStep hT root u) ∨
          (∃ t' : Fin (subdivSlots T hT w root u), x = ⟨u, t'⟩ ∧ t.val ≤ t'.val)
  | 0, t, hrem => absurd (by omega : subdivSlots T hT w root u ≤ t.val) (not_le_of_gt t.isLt)
  | 1, t, hrem => by
    refine ⟨rfl, ?_, ?_⟩
    · refine Walk.IsPath.mk' ?_
      change [⟨u, t⟩, subdivEmbed T hT hw_pos root (treeStep hT root u)].Nodup
      simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, List.not_mem_nil,
        not_false_eq_true, and_true]
      intro h
      exact (adj_treeStep hT hur).ne (congrArg Sigma.fst h)
    · intro x hx
      change x ∈ [⟨u, t⟩, subdivEmbed T hT hw_pos root (treeStep hT root u)] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inr ⟨t, rfl, le_refl _⟩
      · exact Or.inl rfl
  | rem + 2, t, hrem => by
    have hlt : t.val + 1 < subdivSlots T hT w root u := by omega
    obtain ⟨hlen, hpath, hsupp⟩ :=
      upEdgeWalkFrom_spec hT hw_pos root u hur (rem + 1) ⟨t.val + 1, hlt⟩
        (show t.val + 1 + (rem + 1) = subdivSlots T hT w root u by omega)
    refine ⟨?_, ?_, ?_⟩
    · change (upEdgeWalkFrom hT hw_pos root u hur (rem + 1) ⟨t.val + 1, hlt⟩ _).length + 1 = _
      omega
    · refine Walk.IsPath.mk' ?_
      change (⟨u, t⟩ ::
        (upEdgeWalkFrom hT hw_pos root u hur (rem + 1) ⟨t.val + 1, hlt⟩ _).support).Nodup
      rw [List.nodup_cons]
      refine ⟨?_, hpath.support_nodup⟩
      intro hmem
      rcases hsupp _ hmem with h1 | ⟨t', ht', hle⟩
      · exact (adj_treeStep hT hur).ne (congrArg Sigma.fst h1)
      · have hval : t.val = t'.val :=
          congrArg (fun p : SubdivVert T hT w root => p.2.val) ht'
        dsimp only at hle
        omega
    · intro x hx
      change x ∈ ⟨u, t⟩ ::
        (upEdgeWalkFrom hT hw_pos root u hur (rem + 1) ⟨t.val + 1, hlt⟩ _).support at hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact Or.inr ⟨t, rfl, le_refl _⟩
      · rcases hsupp x hx' with h1 | ⟨t', ht', hle⟩
        · exact Or.inl h1
        · dsimp only at hle
          exact Or.inr ⟨t', ht', by omega⟩

/-- Walk climbing the full subdivided edge from `subdivEmbed u` to
`subdivEmbed (treeStep hT root u)`. -/
private noncomputable def upEdgeWalk {T : SimpleGraph V} (hT : T.IsTree) {w : V → V → Nat}
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) (root u : V) (hur : u ≠ root) :
    (subdivGraph T hT hw_pos root).Walk
      (subdivEmbed T hT hw_pos root u) (subdivEmbed T hT hw_pos root (treeStep hT root u)) :=
  upEdgeWalkFrom hT hw_pos root u hur (subdivSlots T hT w root u)
    ⟨0, subdivSlots_pos hT hw_pos root u⟩ (Nat.zero_add _)

private theorem ne_root_of_dist_eq_succ {T : SimpleGraph V} {root u v : V}
    (hdist : T.dist root u = T.dist root v + 1) : u ≠ root := by
  intro h0
  rw [h0, SimpleGraph.dist_self] at hdist
  omega

/-- Lift one `T`-edge `a — b` to a path in `subdivGraph` of length `w a b`. -/
private noncomputable def liftEdge {T : SimpleGraph V} (hT : T.IsTree) {w : V → V → Nat}
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) (root : V) {a b : V} (hadj : T.Adj a b) :
    (subdivGraph T hT hw_pos root).Walk
      (subdivEmbed T hT hw_pos root a) (subdivEmbed T hT hw_pos root b) :=
  open Classical in
  if h : T.dist root a = T.dist root b + 1 then
    have ha : a ≠ root := ne_root_of_dist_eq_succ h
    have hstep : b = treeStep hT root a := treeStep_eq_of_adj_dist_root hT hadj h
    (upEdgeWalk hT hw_pos root a ha).copy rfl (by rw [hstep])
  else
    have h2 : T.dist root b = T.dist root a + 1 :=
      (hT.dist_eq_dist_add_one_of_adj root hadj).resolve_left h
    have hb : b ≠ root := ne_root_of_dist_eq_succ h2
    have hstep : a = treeStep hT root b := treeStep_eq_of_adj_dist_root hT hadj.symm h2
    (upEdgeWalk hT hw_pos root b hb).reverse.copy (by rw [hstep]) rfl

private theorem upEdgeWalk_spec {T : SimpleGraph V} (hT : T.IsTree) {w : V → V → Nat}
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) (root : V) {u v : V} (hadj : T.Adj u v)
    (hdist : T.dist root u = T.dist root v + 1) :
    ∃ (hu : u ≠ root), v = treeStep hT root u ∧
      (upEdgeWalk hT hw_pos root u hu).length = w u v ∧
      (upEdgeWalk hT hw_pos root u hu).IsPath ∧
      ∀ x ∈ (upEdgeWalk hT hw_pos root u hu).support,
        x = subdivEmbed T hT hw_pos root u ∨
        x = subdivEmbed T hT hw_pos root v ∨
        (x.2.val ≠ 0 ∧ x.1 = u ∧ treeStep hT root u = v) := by
  classical
  have hu : u ≠ root := ne_root_of_dist_eq_succ hdist
  have hstep : v = treeStep hT root u := treeStep_eq_of_adj_dist_root hT hadj hdist
  obtain ⟨hlen, hpath, hsupp⟩ :=
    upEdgeWalkFrom_spec hT hw_pos root u hu (subdivSlots T hT w root u)
      ⟨0, subdivSlots_pos hT hw_pos root u⟩ (Nat.zero_add _)
  refine ⟨hu, hstep, ?_, hpath, ?_⟩
  · change (upEdgeWalkFrom hT hw_pos root u hu _ _ _).length = w u v
    rw [hlen]
    simp only [subdivSlots, hu, ↓reduceIte, ← hstep]
  · intro x hx
    rcases hsupp x hx with rfl | ⟨t', rfl, _⟩
    · exact Or.inr (Or.inl (by rw [hstep]))
    · by_cases ht0 : t'.val = 0
      · exact Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext ht0)))
      · exact Or.inr (Or.inr ⟨ht0, rfl, hstep.symm⟩)

private theorem liftEdge_spec {T : SimpleGraph V} (hT : T.IsTree) {w : V → V → Nat}
    (hw_symm : ∀ u v, T.Adj u v → w u v = w v u) (hw_pos : ∀ u v, T.Adj u v → 0 < w u v)
    (root : V) {a b : V} (hadj : T.Adj a b) :
    (liftEdge hT hw_pos root hadj).length = w a b ∧
    (liftEdge hT hw_pos root hadj).IsPath ∧
    ∀ x ∈ (liftEdge hT hw_pos root hadj).support,
      x = subdivEmbed T hT hw_pos root a ∨
      x = subdivEmbed T hT hw_pos root b ∨
      (x.2.val ≠ 0 ∧ ((x.1 = a ∧ treeStep hT root a = b) ∨
        (x.1 = b ∧ treeStep hT root b = a))) := by
  classical
  unfold liftEdge
  by_cases h : T.dist root a = T.dist root b + 1
  · rw [dite_eq_left h]
    obtain ⟨_, _, hlen, hpath, hsupp⟩ := upEdgeWalk_spec hT hw_pos root hadj h
    refine ⟨(Walk.length_copy _ _ _).trans hlen, (Walk.isPath_copy _ _ _).2 hpath, fun x hx => ?_⟩
    rw [Walk.support_copy] at hx
    rcases hsupp x hx with h1 | h2 | ⟨ht0, hxa, hst⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨ht0, Or.inl ⟨hxa, hst⟩⟩)
  · rw [dite_eq_right h]
    have h2 : T.dist root b = T.dist root a + 1 :=
      (hT.dist_eq_dist_add_one_of_adj root hadj).resolve_left h
    obtain ⟨_, _, hlen, hpath, hsupp⟩ := upEdgeWalk_spec hT hw_pos root hadj.symm h2
    refine ⟨?_, (Walk.isPath_copy _ _ _).2 hpath.reverse, fun x hx => ?_⟩
    · rw [Walk.length_copy, Walk.length_reverse, hlen, hw_symm a b hadj]
    · rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hx
      rcases hsupp x hx with h1 | h2 | ⟨ht0, hxb, hst⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr ⟨ht0, Or.inr ⟨hxb, hst⟩⟩)

/-- Lift a `T`-walk to a walk in `subdivGraph` by lifting each edge. -/
private noncomputable def liftWalk {T : SimpleGraph V} (hT : T.IsTree) {w : V → V → Nat}
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) (root : V) :
    ∀ {u v : V}, T.Walk u v →
      (subdivGraph T hT hw_pos root).Walk
        (subdivEmbed T hT hw_pos root u) (subdivEmbed T hT hw_pos root v)
  | _, _, .nil => .nil
  | _, _, .cons hadj q => (liftEdge hT hw_pos root hadj).append
      (liftWalk hT hw_pos root q)

private theorem liftWalk_cons_isPath {T : SimpleGraph V} (hT : T.IsTree) {w : V → V → Nat}
    (hw_symm : ∀ u v, T.Adj u v → w u v = w v u) (hw_pos : ∀ u v, T.Adj u v → 0 < w u v)
    (root : V) {a b c : V} (hadj : T.Adj a b) (q : T.Walk b c)
    (ha_not : a ∉ q.support) (hq_path' : (liftWalk hT hw_pos root q).IsPath)
    (hq_supp : ∀ x ∈ (liftWalk hT hw_pos root q).support,
      (x.2.val = 0 ∧ x.1 ∈ q.support) ∨
      (x.2.val ≠ 0 ∧ x.1 ∈ q.support ∧ treeStep hT root x.1 ∈ q.support)) :
    ((liftEdge hT hw_pos root hadj).append (liftWalk hT hw_pos root q)).IsPath := by
  obtain ⟨_, he_path, he_supp⟩ := liftEdge_spec hT hw_symm hw_pos root hadj
  refine Walk.IsPath.mk' ?_
  rw [Walk.support_append_eq_support_dropLast_append, List.nodup_append]
  refine ⟨he_path.support_nodup.sublist (List.dropLast_sublist _), hq_path'.support_nodup, ?_⟩
  intro x hx_e y hy_q hxy
  subst hxy
  have hx_e' : x ∈ (liftEdge hT hw_pos root hadj).support :=
    (List.dropLast_sublist _).subset hx_e
  have hx_ne_b : x ≠ subdivEmbed T hT hw_pos root b := by
    intro hxb
    have hne : (liftEdge hT hw_pos root hadj).support ≠ [] := Walk.support_ne_nil _
    have hlast := List.dropLast_append_getLast hne
    rw [Walk.getLast_support] at hlast
    have hnd := he_path.support_nodup
    rw [← hlast, List.nodup_append] at hnd
    exact hnd.2.2 x hx_e (subdivEmbed T hT hw_pos root b) (List.mem_singleton_self _) hxb
  rcases he_supp x hx_e' with rfl | hxb | ⟨ht0, ⟨hxa, _⟩ | ⟨hxb, hstep⟩⟩
  · rcases hq_supp _ hy_q with ⟨_, haq⟩ | ⟨ht0, _, _⟩
    · exact ha_not haq
    · exact ht0 rfl
  · exact hx_ne_b hxb
  · rcases hq_supp x hy_q with ⟨ht', _⟩ | ⟨_, hxq, _⟩
    · exact ht0 ht'
    · exact ha_not (hxa ▸ hxq)
  · rcases hq_supp x hy_q with ⟨ht', _⟩ | ⟨_, _, hparq⟩
    · exact ht0 ht'
    · exact ha_not (by rwa [hxb, hstep] at hparq)

private theorem liftWalk_spec {T : SimpleGraph V} (hT : T.IsTree) {w : V → V → Nat}
    (hw_symm : ∀ u v, T.Adj u v → w u v = w v u) (hw_pos : ∀ u v, T.Adj u v → 0 < w u v)
    (root : V) {u v : V} (p : T.Walk u v) (hp : p.IsPath) :
    (liftWalk hT hw_pos root p).length = treeWalkWeight w p ∧
    (liftWalk hT hw_pos root p).IsPath ∧
    ∀ x ∈ (liftWalk hT hw_pos root p).support,
      (x.2.val = 0 ∧ x.1 ∈ p.support) ∨
      (x.2.val ≠ 0 ∧ x.1 ∈ p.support ∧ treeStep hT root x.1 ∈ p.support) := by
  induction p with
  | nil =>
    refine ⟨rfl, Walk.IsPath.nil, ?_⟩
    intro x hx
    simp only [liftWalk, Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact Or.inl ⟨rfl, List.mem_singleton_self _⟩
  | cons hadj q ih =>
    rename_i a b c
    have ha_not : a ∉ q.support := (List.nodup_cons.1 hp.support_nodup).1
    obtain ⟨he_len, _, he_supp⟩ := liftEdge_spec hT hw_symm hw_pos root hadj
    obtain ⟨hq_len, hq_path', hq_supp⟩ := ih hp.of_cons
    refine ⟨?_, liftWalk_cons_isPath hT hw_symm hw_pos root hadj q ha_not hq_path' hq_supp, ?_⟩
    · simp only [liftWalk, Walk.length_append, he_len, hq_len, treeWalkWeight]
    · intro x hx
      simp only [liftWalk] at hx
      rcases (Walk.mem_support_append_iff _ _).1 hx with hx_e | hx_q
      · rcases he_supp x hx_e with rfl | rfl | ⟨ht0, ⟨hxa, hstep⟩ | ⟨hxb, hstep⟩⟩
        · exact Or.inl ⟨rfl, List.mem_cons_self⟩
        · exact Or.inl ⟨rfl, List.mem_cons_of_mem a q.start_mem_support⟩
        · exact Or.inr ⟨ht0, by rw [hxa]; exact List.mem_cons_self,
            by rw [hxa, hstep]; exact List.mem_cons_of_mem a q.start_mem_support⟩
        · exact Or.inr ⟨ht0, by rw [hxb]; exact List.mem_cons_of_mem a q.start_mem_support,
            by rw [hxb, hstep]; exact List.mem_cons_self⟩
      · rcases hq_supp x hx_q with ⟨ht0, hxq⟩ | ⟨ht0, hxq, hparq⟩
        · exact Or.inl ⟨ht0, List.mem_cons_of_mem a hxq⟩
        · exact Or.inr ⟨ht0, List.mem_cons_of_mem a hxq, List.mem_cons_of_mem a hparq⟩

/-- Exact isometry: distance in the subdivided tree between embedded vertices equals
`weightedTreeDist`. -/
private theorem subdivGraph_dist_embed {T : SimpleGraph V} (hT : T.IsTree) {w : V → V → Nat}
    (hw_symm : ∀ u v, T.Adj u v → w u v = w v u) (hw_pos : ∀ u v, T.Adj u v → 0 < w u v)
    (root u v : V) :
    (subdivGraph T hT hw_pos root).dist
        (subdivEmbed T hT hw_pos root u) (subdivEmbed T hT hw_pos root v) =
      weightedTreeDist T hT w u v := by
  have hsubT := subdivGraph_isTree hT hw_pos root
  obtain ⟨hlen, hpath, _⟩ :=
    liftWalk_spec hT hw_symm hw_pos root (treePath hT u v) (treePath_isPath hT u v)
  rw [← path_length_eq_dist_of_isTree hsubT hpath, hlen]
  rfl

/-- The shortest-path `NatMetric` of a tree `T` with symmetric positive integer edge weights `w`.
Distances equal the total weight along the unique `T`-path (`weightedTreeDist`). -/
@[expose]
noncomputable def NatMetric.ofWeightedTree (T : SimpleGraph V) (hT : T.IsTree)
    (w : V → V → Nat) (hw_symm : ∀ u v, T.Adj u v → w u v = w v u)
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) : NatMetric V where
  dist := weightedTreeDist T hT w
  dist_self u := by
    simp only [weightedTreeDist, treePath_self, treeWalkWeight]
  eq_of_dist_eq_zero {u v} h := by
    have root : V := hT.connected.nonempty.some
    have hsubT := subdivGraph_isTree hT hw_pos root
    rw [← subdivGraph_dist_embed hT hw_symm hw_pos root u v] at h
    exact subdivEmbed_injective T hT hw_pos root (hsubT.connected.dist_eq_zero_iff.1 h)
  dist_comm u v := by
    have root : V := hT.connected.nonempty.some
    rw [← subdivGraph_dist_embed hT hw_symm hw_pos root u v,
      ← subdivGraph_dist_embed hT hw_symm hw_pos root v u, SimpleGraph.dist_comm]
  dist_triangle u v x := by
    have root : V := hT.connected.nonempty.some
    have hsubT := subdivGraph_isTree hT hw_pos root
    rw [← subdivGraph_dist_embed hT hw_symm hw_pos root u x,
      ← subdivGraph_dist_embed hT hw_symm hw_pos root u v,
      ← subdivGraph_dist_embed hT hw_symm hw_pos root v x]
    exact hsubT.connected.dist_triangle

@[simp]
theorem NatMetric.ofWeightedTree_dist (T : SimpleGraph V) (hT : T.IsTree)
    (w : V → V → Nat) (hw_symm : ∀ u v, T.Adj u v → w u v = w v u)
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) (u v : V) :
    (NatMetric.ofWeightedTree T hT w hw_symm hw_pos).dist u v = weightedTreeDist T hT w u v :=
  rfl

/-- Adjacent vertices in a weighted tree are at distance equal to their edge weight. -/
theorem NatMetric.ofWeightedTree_dist_of_adj (T : SimpleGraph V) (hT : T.IsTree)
    (w : V → V → Nat) (hw_symm : ∀ u v, T.Adj u v → w u v = w v u)
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) {u v : V} (hadj : T.Adj u v) :
    (NatMetric.ofWeightedTree T hT w hw_symm hw_pos).dist u v = w u v := by
  have hp : (Walk.cons hadj .nil : T.Walk u v).IsPath := Walk.IsPath.of_adj hadj
  have heq : treePath hT u v = Walk.cons hadj .nil := (treePath_eq_of_isPath hT hp).symm
  simp only [NatMetric.ofWeightedTree_dist, weightedTreeDist, heq, treeWalkWeight, Nat.add_zero]

/-- Unit weights recover the unweighted shortest-path tree metric. -/
theorem NatMetric.ofWeightedTree_one_dist (T : SimpleGraph V) (hT : T.IsTree) (u v : V) :
    (NatMetric.ofWeightedTree T hT (fun _ _ => 1) (fun _ _ _ => rfl)
      (fun _ _ _ => Nat.zero_lt_one)).dist u v = T.dist u v := by
  have hlen : ∀ {a b : V} (p : T.Walk a b), treeWalkWeight (fun _ _ => 1) p = p.length := by
    intro a b p
    induction p with
    | nil => rfl
    | cons _ p ih => simp only [treeWalkWeight, Walk.length_cons, ih, Nat.add_comm]
  simp only [NatMetric.ofWeightedTree_dist, weightedTreeDist, hlen, treePath_length]

/-- Lazy real-server update on `V` tracking a virtual configuration `v'` in `W` along `ι : V → W`:
stay if `r` is already covered, otherwise move the real server whose virtual copy reached `ι r`. -/
private noncomputable def lazyEmbedNext {W : Type} {k : Nat} (ι : V → W)
    (s : Fin k → V) (v' : Fin k → W) (r : V) : Fin k → V :=
  open Classical in
  if ∃ i, s i = r then s
  else if h : ∃ j, v' j = ι r then Function.update s (Classical.choose h) r else s

private theorem lazyEmbedNext_spec {W : Type} {k : Nat} (ι : V → W)
    (s : Fin k → V) (v' : Fin k → W) (r : V) (hv' : ∃ j, v' j = ι r) :
    (∃ i, lazyEmbedNext ι s v' r i = r) ∧
      (lazyEmbedNext ι s v' r = s ∨
        ∃ j, v' j = ι r ∧ lazyEmbedNext ι s v' r = Function.update s j r) := by
  classical
  by_cases hs : ∃ i, s i = r
  · simp only [lazyEmbedNext, hs, ↓reduceIte, true_or, and_true]
  · simp only [lazyEmbedNext, hs, hv', ↓reduceIte, ↓reduceDIte]
    exact ⟨⟨_, Function.update_self ..⟩, Or.inr ⟨_, Classical.choose_spec hv', rfl⟩⟩

private theorem moveCost_lazyEmbedNext_add_le {W : Type} (M : NatMetric W) {k : Nat}
    (ι : V → W) (s : Fin k → V) (v v' : Fin k → W) (r : V) (hv' : ∃ j, v' j = ι r) :
    moveCost M (ι ∘ s) (ι ∘ lazyEmbedNext ι s v' r) +
        moveCost M (ι ∘ lazyEmbedNext ι s v' r) v' ≤
      moveCost M (ι ∘ s) v + moveCost M v v' := by
  have htri := moveCost_triangle M (ι ∘ s) v v'
  rcases (lazyEmbedNext_spec ι s v' r hv').2 with h | ⟨j, hj, h⟩
  · rw [h, moveCost_self]
    omega
  · have hupd : moveCost M (ι ∘ s) (ι ∘ Function.update s j r) +
        moveCost M (ι ∘ Function.update s j r) v' ≤ moveCost M (ι ∘ s) v' := by
      unfold moveCost
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i = j
      · subst hi
        simp only [Function.comp_apply, Function.update_self, hj, M.dist_self, Nat.add_zero,
          le_refl]
      · simp only [Function.comp_apply, Function.update_of_ne hi, M.dist_self, Nat.zero_add,
          le_refl]
    rw [h]
    omega

/-- **Chrobak–Larmore (1991)** Double Coverage strategy on an arbitrary positive-integer weighted
tree `(T, w)`. Virtual servers execute `doubleCoverageTree` on the edge-subdivided tree while the
observable server configuration stays strictly on original vertices `V` via lazy simulation. -/
noncomputable def doubleCoverageWeightedTree (T : SimpleGraph V) (hT : T.IsTree)
    (w : V → V → Nat) (hw_symm : ∀ u v, T.Adj u v → w u v = w v u)
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) (n : Nat) :
    DetStrategy (problem (NatMetric.ofWeightedTree T hT w hw_symm hw_pos) (n + 1)) where
  Mem := (Fin (n + 1) → V) × (Fin (n + 1) → SubdivVert T hT w hT.connected.nonempty.some)
  ValidMem _ := True
  project x := x.1
  init s₀ := (s₀, subdivEmbed T hT hw_pos hT.connected.nonempty.some ∘ s₀)
  step x r :=
    let root := hT.connected.nonempty.some
    let G := subdivGraph T hT hw_pos root
    let hG := subdivGraph_isTree hT hw_pos root
    let ι := subdivEmbed T hT hw_pos root
    let v' := dcTreeStep G hG x.2 (ι r)
    (lazyEmbedNext ι x.1 v' r, v')
  valid_init _ := ⟨trivial, rfl⟩
  valid_step r _ :=
    ⟨trivial, (lazyEmbedNext_spec _ _ _ r (exists_dcTreeStep_eq _ _ _ _)).1⟩

private theorem doubleCoverageWeightedTree_costFrom_le_subdiv (T : SimpleGraph V) (hT : T.IsTree)
    (w : V → V → Nat) (hw_symm : ∀ u v, T.Adj u v → w u v = w v u)
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) {n : Nat}
    (reqs : List V) :
    ∀ (s : Fin (n + 1) → V)
      (v : Fin (n + 1) → SubdivVert T hT w hT.connected.nonempty.some),
      (doubleCoverageWeightedTree T hT w hw_symm hw_pos n).costFrom (s, v) reqs ≤
        (doubleCoverageTree (subdivGraph T hT hw_pos hT.connected.nonempty.some)
          (subdivGraph_isTree hT hw_pos hT.connected.nonempty.some) n).costFrom v
          (reqs.map (subdivEmbed T hT hw_pos hT.connected.nonempty.some)) +
        moveCost (NatMetric.ofTree (subdivGraph T hT hw_pos hT.connected.nonempty.some)
          (subdivGraph_isTree hT hw_pos hT.connected.nonempty.some))
          (subdivEmbed T hT hw_pos hT.connected.nonempty.some ∘ s) v := by
  set root := hT.connected.nonempty.some
  set G := subdivGraph T hT hw_pos root
  set hG := subdivGraph_isTree hT hw_pos root
  set ι := subdivEmbed T hT hw_pos root
  induction reqs with
  | nil =>
    intro _ _
    exact Nat.zero_le _
  | cons r rs ih =>
    intro s v
    set v' := dcTreeStep G hG v (ι r)
    set s' := lazyEmbedNext ι s v' r
    have hih := ih s' v'
    have hstep := moveCost_lazyEmbedNext_add_le (NatMetric.ofTree G hG) ι s v v' r
      (exists_dcTreeStep_eq G hG v (ι r))
    have hiso : moveCost (NatMetric.ofWeightedTree T hT w hw_symm hw_pos) s s' =
        moveCost (NatMetric.ofTree G hG) (ι ∘ s) (ι ∘ s') := by
      unfold moveCost
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (subdivGraph_dist_embed hT hw_symm hw_pos root (s i) (s' i)).symm
    change moveCost (NatMetric.ofWeightedTree T hT w hw_symm hw_pos) s s' +
        (doubleCoverageWeightedTree T hT w hw_symm hw_pos n).costFrom (s', v') rs ≤
      moveCost (NatMetric.ofTree G hG) v v' +
        (doubleCoverageTree G hG n).costFrom v' (rs.map ι) +
        moveCost (NatMetric.ofTree G hG) (ι ∘ s) v
    change (doubleCoverageWeightedTree T hT w hw_symm hw_pos n).costFrom (s', v') rs ≤
      (doubleCoverageTree G hG n).costFrom v' (rs.map ι) +
        moveCost (NatMetric.ofTree G hG) (ι ∘ s') v' at hih
    change moveCost (NatMetric.ofTree G hG) (ι ∘ s) (ι ∘ s') +
        moveCost (NatMetric.ofTree G hG) (ι ∘ s') v' ≤
      moveCost (NatMetric.ofTree G hG) (ι ∘ s) v +
        moveCost (NatMetric.ofTree G hG) v v' at hstep
    rw [hiso]
    omega

private theorem map_embed_validSchedule {W : Type} (M₁ : NatMetric V) (M₂ : NatMetric W)
    (ι : V → W) (hiso : ∀ u v, M₁.dist u v = M₂.dist (ι u) (ι v)) {k : Nat}
    {s : Fin k → V} {reqs : List V} {states : List (Fin k → V)}
    (hv : (problem M₁ k).ValidSchedule s reqs states) :
    (problem M₂ k).ValidSchedule (ι ∘ s) (reqs.map ι) (states.map (ι ∘ ·)) ∧
      (problem M₂ k).scheduleCost (ι ∘ s) (reqs.map ι) (states.map (ι ∘ ·)) =
        (problem M₁ k).scheduleCost s reqs states := by
  induction hv using Problem.ValidSchedule.induction (P := problem M₁ k) with
  | nil => exact ⟨trivial, rfl⟩
  | cons s r rs s' ss hstep _ ih =>
    obtain ⟨i, hi⟩ := hstep
    refine ⟨⟨⟨i, congrArg ι hi⟩, ih.1⟩, ?_⟩
    change moveCost M₂ (ι ∘ s) (ι ∘ s') + _ = moveCost M₁ s s' + _
    have hmv : moveCost M₂ (ι ∘ s) (ι ∘ s') = moveCost M₁ s s' := by
      unfold moveCost
      exact Finset.sum_congr rfl fun j _ => (hiso (s j) (s' j)).symm
    rw [hmv, ih.2]

private theorem matchCost_embed {W : Type} (M₁ : NatMetric V) (M₂ : NatMetric W)
    (ι : V → W) (hiso : ∀ u v, M₁.dist u v = M₂.dist (ι u) (ι v)) {k : Nat}
    (s t : Fin k → V) :
    matchCost M₂ (ι ∘ s) (ι ∘ t) = matchCost M₁ s t := by
  have halong : ∀ σ, matchCostAlong M₂ (ι ∘ s) (ι ∘ t) σ = matchCostAlong M₁ s t σ := fun σ => by
    unfold matchCostAlong
    exact Finset.sum_congr rfl fun i _ => (hiso (s i) (t (σ i))).symm
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, hσ⟩ := exists_matchCost_eq M₁ s t
    exact (matchCost_le M₂ (ι ∘ s) (ι ∘ t) σ).trans_eq ((halong σ).trans hσ.symm)
  · obtain ⟨σ, hσ⟩ := exists_matchCost_eq M₂ (ι ∘ s) (ι ∘ t)
    exact (matchCost_le M₁ s t σ).trans_eq ((halong σ).symm.trans hσ.symm)

private theorem pairSum_embed {W : Type} (M₁ : NatMetric V) (M₂ : NatMetric W)
    (ι : V → W) (hiso : ∀ u v, M₁.dist u v = M₂.dist (ι u) (ι v)) {k : Nat}
    (s : Fin k → V) :
    pairSum M₂ (ι ∘ s) = pairSum M₁ s := by
  unfold pairSum
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => (hiso (s i) (s j)).symm

/-- **Chrobak–Larmore (1991), weighted trees, arbitrary offline start.** On any tree `T` with
symmetric positive integer edge weights `w`, `doubleCoverageWeightedTree` from `s₀` costs at most
`k = n + 1` times any valid offline schedule from any `s_off`, plus
`k * matchCost s₀ s_off + pairSum s₀ / 2`. -/
theorem doubleCoverageWeightedTree_cost_le (T : SimpleGraph V) (hT : T.IsTree)
    (w : V → V → Nat) (hw_symm : ∀ u v, T.Adj u v → w u v = w v u)
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) {n : Nat}
    (s₀ s_off : Fin (n + 1) → V) (reqs : List V) (offStates : List (Fin (n + 1) → V))
    (hv : (problem (NatMetric.ofWeightedTree T hT w hw_symm hw_pos) (n + 1)).ValidSchedule
      s_off reqs offStates) :
    (doubleCoverageWeightedTree T hT w hw_symm hw_pos n).cost s₀ reqs ≤
      (n + 1) * (problem (NatMetric.ofWeightedTree T hT w hw_symm hw_pos) (n + 1)).scheduleCost
        s_off reqs offStates +
      ((n + 1) * matchCost (NatMetric.ofWeightedTree T hT w hw_symm hw_pos) s₀ s_off +
        pairSum (NatMetric.ofWeightedTree T hT w hw_symm hw_pos) s₀ / 2) := by
  set root := hT.connected.nonempty.some
  set G := subdivGraph T hT hw_pos root
  set hG := subdivGraph_isTree hT hw_pos root
  set ι := subdivEmbed T hT hw_pos root
  set Mw := NatMetric.ofWeightedTree T hT w hw_symm hw_pos
  set Mg := NatMetric.ofTree G hG
  have hiso : ∀ u v, Mw.dist u v = Mg.dist (ι u) (ι v) := fun u v =>
    (subdivGraph_dist_embed hT hw_symm hw_pos root u v).symm
  have hlazy : (doubleCoverageWeightedTree T hT w hw_symm hw_pos n).cost s₀ reqs ≤
      (doubleCoverageTree G hG n).cost (ι ∘ s₀) (reqs.map ι) := by
    rw [(doubleCoverageWeightedTree T hT w hw_symm hw_pos n).cost_eq_costFrom trivial reqs,
      (doubleCoverageTree G hG n).cost_eq_costFrom trivial (reqs.map ι)]
    have h := doubleCoverageWeightedTree_costFrom_le_subdiv T hT w hw_symm hw_pos reqs s₀ (ι ∘ s₀)
    have h0 : moveCost (NatMetric.ofTree G hG) (ι ∘ s₀) (ι ∘ s₀) = 0 := moveCost_self _ _
    change (doubleCoverageWeightedTree T hT w hw_symm hw_pos n).costFrom (s₀, ι ∘ s₀) reqs ≤
      (doubleCoverageTree G hG n).costFrom (ι ∘ s₀) (reqs.map ι) +
        moveCost (NatMetric.ofTree G hG) (ι ∘ s₀) (ι ∘ s₀) at h
    change (doubleCoverageWeightedTree T hT w hw_symm hw_pos n).costFrom (s₀, ι ∘ s₀) reqs ≤
      (doubleCoverageTree G hG n).costFrom (ι ∘ s₀) (reqs.map ι)
    omega
  obtain ⟨hv_sub, hc_sub⟩ := map_embed_validSchedule Mw Mg ι hiso hv
  have hdc := doubleCoverageTree_cost_le G hG (ι ∘ s₀) (ι ∘ s_off) (reqs.map ι)
    (offStates.map (ι ∘ ·)) hv_sub
  rw [hc_sub, matchCost_embed Mw Mg ι hiso, pairSum_embed Mw Mg ι hiso] at hdc
  exact hlazy.trans hdc

/-- **Chrobak–Larmore (1991), weighted trees.** Double Coverage with `k = n + 1` servers on any
positive-integer weighted tree `(T, w)` is `k`-competitive from every initial configuration `s₀`,
with additive constant `pairSum s₀ / 2`. -/
theorem doubleCoverageWeightedTree_isCompetitiveFrom (T : SimpleGraph V) (hT : T.IsTree)
    (w : V → V → Nat) (hw_symm : ∀ u v, T.Adj u v → w u v = w v u)
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) {n : Nat} (s₀ : Fin (n + 1) → V) :
    (doubleCoverageWeightedTree T hT w hw_symm hw_pos n).IsCompetitiveFrom s₀ (n + 1)
      (pairSum (NatMetric.ofWeightedTree T hT w hw_symm hw_pos) s₀ / 2) := by
  intro reqs offStates hv
  have h := doubleCoverageWeightedTree_cost_le T hT w hw_symm hw_pos s₀ s₀ reqs offStates hv
  rwa [matchCost_self, Nat.mul_zero, Nat.zero_add] at h

end WeightedTree

/-! ### Exact `k`-optimality on trees -/

/-- Exact optimality of the deterministic competitive ratio `k = n + 1` on any unit-edge tree with
at least `k + 1` vertices: `doubleCoverageTree` is `k`-competitive from `s₀`, while no
deterministic strategy achieves any rational ratio `p / q < k` with any additive constant. -/
theorem doubleCoverageTree_optimal_ratio {V : Type} (T : SimpleGraph V) (hT : T.IsTree) {n : Nat}
    {s₀ : Fin (n + 1) → V} (hs₀ : Function.Injective s₀) {z : V} (hz : ∀ i, s₀ i ≠ z) :
    (doubleCoverageTree T hT n).IsCompetitiveFrom s₀ (n + 1)
        (pairSum (NatMetric.ofTree T hT) s₀ / 2) ∧
      (let P := problem (NatMetric.ofTree T hT) (n + 1)
       ∀ (A : DetStrategy P) {p q : Nat}, p < (n + 1) * q → ∀ b : Nat,
         ∃ reqs offStates, P.ValidSchedule s₀ reqs offStates ∧
           p * P.scheduleCost s₀ reqs offStates + b < q * A.cost s₀ reqs) :=
  ⟨doubleCoverageTree_isCompetitiveFrom T hT s₀,
    fun A _ _ hpq b =>
      exists_ratio_violation (NatMetric.ofTree T hT) hs₀ hz A hpq b⟩

/-- Exact optimality of the deterministic competitive ratio `k = n + 1` on any positive-integer
weighted tree `(T, w)` with at least `k + 1` vertices. -/
theorem doubleCoverageWeightedTree_optimal_ratio {V : Type} (T : SimpleGraph V) (hT : T.IsTree)
    (w : V → V → Nat) (hw_symm : ∀ u v, T.Adj u v → w u v = w v u)
    (hw_pos : ∀ u v, T.Adj u v → 0 < w u v) {n : Nat}
    {s₀ : Fin (n + 1) → V} (hs₀ : Function.Injective s₀) {z : V} (hz : ∀ i, s₀ i ≠ z) :
    (doubleCoverageWeightedTree T hT w hw_symm hw_pos n).IsCompetitiveFrom s₀ (n + 1)
        (pairSum (NatMetric.ofWeightedTree T hT w hw_symm hw_pos) s₀ / 2) ∧
      (let P := problem (NatMetric.ofWeightedTree T hT w hw_symm hw_pos) (n + 1)
       ∀ (A : DetStrategy P) {p q : Nat}, p < (n + 1) * q → ∀ b : Nat,
         ∃ reqs offStates, P.ValidSchedule s₀ reqs offStates ∧
           p * P.scheduleCost s₀ reqs offStates + b < q * A.cost s₀ reqs) :=
  ⟨doubleCoverageWeightedTree_isCompetitiveFrom T hT w hw_symm hw_pos s₀,
    fun A _ _ hpq b =>
      exists_ratio_violation (NatMetric.ofWeightedTree T hT w hw_symm hw_pos) hs₀ hz A hpq b⟩

end Cslib.DataStructure.KServer
