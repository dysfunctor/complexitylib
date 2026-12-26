/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.FacilityLocation.Cycle
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.NearVertex
import CslibFrontier.GameTheory.Mechanism.FacilityLocation.Interval
import CslibFrontier.Tactic.LinarithCast

/-!
# Arbitrary-cycle dictatorship on metric graphs (Schummer–Vohra Theorem 2)

This module proves the full arbitrary-cycle dictatorship theorem of [SchummerVohra2002],
Theorem 2 (Section 4, p. 21 of the January 2001 author preprint; surveyed in
[SchummerVohra2007], §10.6, p. 263), superseding the shortest-cycle-only step in
`CslibFrontier.GameTheory.Mechanism.FacilityLocation.Cycle`:

On any finite connected weighted metric graph `MetricGraph W` containing at least one cycle, every
deterministic strategyproof and onto facility-location mechanism has a **single** dictator `i₀`
whose report determines the outcome simultaneously on **every** cycle `c.IsCycle` in `W.graph` —
and in fact on the entire **cycle core** `cycleCore W` (the union of all cycles and all simple
paths connecting cycles).

## Proof structure

1. **Cycle core geometry (`InCycleCore`, `cycleCore`)**: every edge outside `InCycleCore W` is a
   bridge separating an acyclic tail from `cycleCore W`. Consequently, `cycleCore W` is
   geodesically convex (`isConvex_cycleCore`), and leaving `cycleCore W` along a non-core dart `d'`
   moves strictly away from every point of `cycleCore W`
   (`dist_cycleCore_edgePoint_of_not_inCycleCore`).
2. **Two-agent dart and vertex propagation**: starting from a shortest cycle `c₀` where a two-agent
   strategyproof mechanism unanimous on `cycleCore W` is dictatorial (by
   `finTwo_cycleDictator_of_isShortestCycle`), local Moulin monotonicity propagates unilateral
   pulling along every dart of `InCycleCore W` (`dartProp0_of_fst_fixed`) and across every vertex
   of `cycleCore W` (`vertex_propagation`), yielding uniform local dictatorship on `cycleCore W`.
3. **Distance induction on `cycleCore W`**: because `cycleCore W` is geodesically convex and
   non-core darts move strictly farther from every point in `cycleCore W`, natural-number induction
   in fixed increments `η / 2` extends local dictatorship to global two-agent dictatorship on all
   of `cycleCore W` (`finTwo_cycleCoreDictator`).
4. **Finite-agent lifting**: `exists_dictator_on_of_finTwo` lifts two-agent dictatorship on
   `cycleCore W` to any finite nonempty electorate (`exists_cycleCoreDictator`), yielding
   simultaneous arbitrary-cycle dictatorship (`exists_cycleDictator_forall`) and the verbatim
   single-cycle statement of Theorem 2 (`exists_cycleDictator`).

## Main definitions

* `Cslib.GameTheory.FacilityLocation.InCycleCore`: predicate that an edge belongs to a simple path
  between two (not necessarily distinct) cycle vertices of `W.graph`.
* `Cslib.GameTheory.FacilityLocation.cycleCore`: the subset of `MetricGraph W` formed by all
  closed edges in `InCycleCore W`.

## Main results

* `Cslib.GameTheory.FacilityLocation.range_circleMap_subset_cycleCore`: every cycle `c.IsCycle`
  lies inside `cycleCore W`.
* `Cslib.GameTheory.FacilityLocation.isConvex_cycleCore`: `cycleCore W` is geodesically convex in
  `MetricGraph W`.
* `Cslib.GameTheory.FacilityLocation.exists_cycleCoreDictator`: every deterministic strategyproof
  onto mechanism on a finite non-acyclic metric graph is dictatorial on `cycleCore W`.
* `Cslib.GameTheory.FacilityLocation.exists_cycleDictator_forall`: a single agent dictates
  simultaneously on every cycle `c.IsCycle` of `W.graph`.
* `Cslib.GameTheory.FacilityLocation.exists_cycleDictator`: **Theorem 2** of [SchummerVohra2002]
  for any arbitrary cycle `c.IsCycle` in a finite connected metric graph.

## References

* [J. Schummer and R. V. Vohra, *Strategy-proof Location on a Network*][SchummerVohra2002]
* [J. Schummer and R. V. Vohra, *Mechanism Design without Money*][SchummerVohra2007]
-/

public section

namespace Cslib.GameTheory.FacilityLocation

open SimpleGraph SimpleGraph.MetricGraph Cslib.ForMathlib.SimpleGraph.MetricGraph

/-! ### Cycle core of a weighted graph -/

/-- An edge `e` lies in the **cycle core** of `W.graph` if it belongs to a simple path between
two (not necessarily distinct) vertices that each lie on a cycle of `W.graph`. This comprises
every edge of every cycle and every edge on any simple path connecting two cycles. -/
@[expose] def InCycleCore {V : Type*} (W : WeightedGraph V) (e : Sym2 V) : Prop :=
  ∃ (u v : V) (c₁ : W.graph.Walk u u) (c₂ : W.graph.Walk v v) (p : W.graph.Walk u v),
    c₁.IsCycle ∧ c₂.IsCycle ∧ p.IsPath ∧ e ∈ p.edges

/-- The **cycle core** of `MetricGraph W`: the union of all closed edges whose underlying edge
lies in `InCycleCore W`. -/
@[expose] def cycleCore {V : Type*} (W : WeightedGraph V) : Set (MetricGraph W) :=
  { x | ∃ (d : W.graph.Dart) (t : unitInterval), InCycleCore W d.edge ∧ x = edgePoint d t }

section CycleCoreGeometry

variable {V : Type*} {W : WeightedGraph V}

/-- Every edge of any cycle lies in `InCycleCore W`. -/
theorem inCycleCore_of_mem_cycle {v₀ : V} {c : W.graph.Walk v₀ v₀} (hc : c.IsCycle)
    {e : Sym2 V} (he : e ∈ c.edges) : InCycleCore W e := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : W.graph.Adj a b := c.adj_of_mem_edges he
    have ha : a ∈ c.support := Walk.fst_mem_support_of_mem_edges c he
    have hb : b ∈ c.support := Walk.snd_mem_support_of_mem_edges c he
    exact ⟨a, b, c.rotate a ha, c.rotate b hb, Walk.cons hadj .nil,
      (c.isCycle_rotate ha).mpr hc, (c.isCycle_rotate hb).mpr hc,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]), by simp⟩

/-- Every point on any cycle `c.IsCycle` belongs to `cycleCore W`. -/
theorem range_circleMap_subset_cycleCore {v₀ : V} {c : W.graph.Walk v₀ v₀}
    (hc : c.IsCycle) : Set.range (circleMap hc) ⊆ cycleCore W := by
  classical
  rintro _ ⟨s, rfl⟩
  rcases circleMap_local_dichotomy hc s with
    ⟨d, t, δ, hd_mem, ht0, ht1, hδ, hmap⟩ |
    ⟨v, d₁, _, _, _, hd₁_fst, _, _, hd₁_mem, _, hs_v, _, _⟩
  · obtain ⟨_, _, h0, h1, hcm⟩ := hmap 0 ⟨by linarith, hδ.le⟩
    simp only [add_zero, zero_div] at hcm
    exact ⟨d, ⟨t, ht0.le, ht1.le⟩,
      inCycleCore_of_mem_cycle hc (Walk.edge_mem_edges_of_mem_darts hd_mem), hcm⟩
  · refine ⟨d₁, 0, inCycleCore_of_mem_cycle hc hd₁_mem, ?_⟩
    rw [hs_v, ← hd₁_fst, edgePoint_zero]

private lemma vertex_mem_cycleCore_iff (v : V) :
    (vertex v : MetricGraph W) ∈ cycleCore W ↔
      ∃ d : W.graph.Dart, d.fst = v ∧ InCycleCore W d.edge := by
  constructor
  · rintro ⟨d, t, hcore, heq⟩
    rcases edgePoint_eq_vertex_iff.mp heq.symm with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨d, rfl, hcore⟩
    · exact ⟨d.symm, rfl, by simpa only [Dart.edge_symm] using hcore⟩
  · rintro ⟨d, rfl, hcore⟩
    exact ⟨d, 0, hcore, (edgePoint_zero d).symm⟩

private lemma inCycleCore_of_reachable_deleteEdges (d : W.graph.Dart)
    (hreach : (W.graph.deleteEdges {d.edge}).Reachable d.fst d.snd) :
    InCycleCore W d.edge := by
  have hnb : ¬ W.graph.IsBridge d.edge := fun hb => (isBridge_iff.mp hb) hreach
  rw [isBridge_iff_forall_cycle_notMem d.adj] at hnb
  push Not at hnb
  obtain ⟨_, _, hc, hed⟩ := hnb
  exact inCycleCore_of_mem_cycle hc hed

private lemma reachable_deleteEdges_of_walk_notMem {u v : V} {e : Sym2 V}
    (p : W.graph.Walk u v) (hp : e ∉ p.edges) :
    (W.graph.deleteEdges {e}).Reachable u v := by
  induction p with
  | nil => exact .refl _
  | @cons a b c hadj q ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hp
    exact (SimpleGraph.Adj.reachable (G := W.graph.deleteEdges {e})
      ⟨hadj, by simp [Ne.symm hp.1]⟩).trans (ih hp.2)

private lemma exists_cycle_reachable_deleteEdges {x : V}
    (hx : (vertex x : MetricGraph W) ∈ cycleCore W) (e : Sym2 V) :
    ∃ (u : V) (c : W.graph.Walk u u), c.IsCycle ∧ (W.graph.deleteEdges {e}).Reachable x u := by
  classical
  obtain ⟨d, rfl, u₁, u₂, c₁, c₂, p, hc₁, hc₂, hp, hdp⟩ := (vertex_mem_cycleCore_iff x).mp hx
  have hx_sup : d.fst ∈ p.support := Walk.fst_mem_support_of_mem_edges p hdp
  let p₁ := p.takeUntil d.fst hx_sup
  let p₂ := p.dropUntil d.fst hx_sup
  have hnd : (p₁.edges ++ p₂.edges).Nodup := by
    rw [← Walk.edges_append, p.take_spec hx_sup]
    exact hp.isTrail.edges_nodup
  by_cases he1 : e ∈ p₁.edges
  · exact ⟨u₂, c₂, hc₂, reachable_deleteEdges_of_walk_notMem p₂
      fun h => (List.nodup_append.mp hnd).2.2 e he1 e h rfl⟩
  · exact ⟨u₁, c₁, hc₁, reachable_deleteEdges_of_walk_notMem p₁.reverse
      (by rwa [Walk.edges_reverse, List.mem_reverse])⟩

private lemma not_reachable_deleteEdges_of_not_inCycleCore {d : W.graph.Dart}
    (hnot : ¬ InCycleCore W d.edge)
    (hfst : (vertex d.fst : MetricGraph W) ∈ cycleCore W)
    {w : V} (hw : (vertex w : MetricGraph W) ∈ cycleCore W) :
    ¬ (W.graph.deleteEdges {d.edge}).Reachable d.snd w := by
  classical
  intro hreach
  have hbridge : ¬ (W.graph.deleteEdges {d.edge}).Reachable d.fst d.snd := fun h =>
    hnot (inCycleCore_of_reachable_deleteEdges d h)
  obtain ⟨u₁, c₁, hc₁, hr₁⟩ := exists_cycle_reachable_deleteEdges hfst d.edge
  obtain ⟨u₂, c₂, hc₂, hr₂⟩ := exists_cycle_reachable_deleteEdges hw d.edge
  obtain ⟨p₁, hp₁⟩ := hr₁.symm.exists_isPath
  obtain ⟨p₂, hp₂⟩ := (hreach.trans hr₂).exists_isPath
  let q₁ : W.graph.Walk u₁ d.fst := p₁.mapLe (deleteEdges_le {d.edge})
  let q₂ : W.graph.Walk d.snd u₂ := p₂.mapLe (deleteEdges_le {d.edge})
  have hdisj z (hz1 : z ∈ q₁.support) (hz2 : z ∈ q₂.support) : False := hbridge <|
    SimpleGraph.Reachable.trans
      (SimpleGraph.Reachable.symm ⟨p₁.dropUntil z (by simpa [q₁, Walk.mapLe] using hz1)⟩)
      (SimpleGraph.Reachable.symm ⟨p₂.takeUntil z (by simpa [q₂, Walk.mapLe] using hz2)⟩)
  have happ : (q₁.append (Walk.cons d.adj q₂)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons]
    exact List.nodup_append.mpr ⟨(hp₁.mapLe (deleteEdges_le {d.edge})).support_nodup,
      (hp₂.mapLe (deleteEdges_le {d.edge})).support_nodup,
      fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  exact hnot ⟨u₁, u₂, c₁, c₂, q₁.append (Walk.cons d.adj q₂), hc₁, hc₂, happ,
    (Walk.edges_append q₁ _).symm ▸ (Walk.edges_cons d.adj q₂).symm ▸
      List.mem_append_right _ (List.mem_cons_self ..)⟩

private lemma walkLength_ge_of_reachable_deleteEdges {d : W.graph.Dart}
    (hnot : ¬ InCycleCore W d.edge)
    (hfst : (vertex d.fst : MetricGraph W) ∈ cycleCore W)
    {w : V} (hw : (vertex w : MetricGraph W) ∈ cycleCore W) :
    ∀ {a : V} (p : W.graph.Walk a w),
      (W.graph.deleteEdges {d.edge}).Reachable d.snd a →
      W.weight d.edge + (W.graph.vertexDist W.weight d.fst w).toReal ≤ walkLength W.weight p := by
  have hbridge : ¬ (W.graph.deleteEdges {d.edge}).Reachable d.fst d.snd := fun h =>
    hnot (inCycleCore_of_reachable_deleteEdges d h)
  have hnw := not_reachable_deleteEdges_of_not_inCycleCore hnot hfst hw
  intro a p
  induction p with
  | nil => exact fun h => absurd h hnw
  | @cons x y z hadj q ih =>
    intro hreach
    rw [walkLength_cons]
    by_cases he : s(x, y) = d.edge
    · rw [he]
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hreach.symm hbridge
      · linarith [ENNReal.toReal_le_of_le_ofReal (walkLength_nonneg W.weight W.weight_nonneg q)
          (vertexDist_le q)]
    · have hadj' : (W.graph.deleteEdges {d.edge}).Adj x y := ⟨hadj, by simp [he]⟩
      have hpos : 0 ≤ W.weight s(x, y) := (W.dart_weight_pos ⟨(x, y), hadj⟩).le
      linarith [ih hw hnw (hreach.trans hadj'.reachable)]

private lemma vertexDist_ge_of_reachable_deleteEdges [Finite V] {d : W.graph.Dart}
    (hnot : ¬ InCycleCore W d.edge)
    (hfst : (vertex d.fst : MetricGraph W) ∈ cycleCore W)
    {w : V} (hw : (vertex w : MetricGraph W) ∈ cycleCore W)
    {a : V} (hreach : (W.graph.deleteEdges {d.edge}).Reachable d.snd a) :
    W.weight d.edge + (W.graph.vertexDist W.weight d.fst w).toReal ≤
      (W.graph.vertexDist W.weight a w).toReal := by
  obtain ⟨p, _, hp⟩ := exists_isPath_walkLength_eq_vertexDist W.weight_nonneg (W.connected a w)
  rw [← hp, ENNReal.toReal_ofReal (walkLength_nonneg W.weight W.weight_nonneg p)]
  exact walkLength_ge_of_reachable_deleteEdges hnot hfst hw p hreach

private lemma dist_cycleCore_vertex_ge_of_reachable_deleteEdges [Finite V] {d : W.graph.Dart}
    (hnot : ¬ InCycleCore W d.edge)
    (hfst : (vertex d.fst : MetricGraph W) ∈ cycleCore W)
    {b : MetricGraph W} (hb : b ∈ cycleCore W)
    {u : V} (hreach : (W.graph.deleteEdges {d.edge}).Reachable d.snd u) :
    dist b (vertex d.fst) + W.weight d.edge ≤ dist b (vertex u) := by
  obtain ⟨d_b, t_b, hcore_b, rfl⟩ := hb
  have hge_fst := vertexDist_ge_of_reachable_deleteEdges hnot hfst
    ((vertex_mem_cycleCore_iff _).mpr ⟨d_b, rfl, hcore_b⟩) hreach
  have hge_snd := vertexDist_ge_of_reachable_deleteEdges hnot hfst (w := d_b.snd)
    ((vertex_mem_cycleCore_iff _).mpr ⟨d_b.symm, rfl, by simpa only [Dart.edge_symm] using hcore_b⟩)
    hreach
  rw [dist_edgePoint_vertex, dist_edgePoint_vertex,
    vertexDist_comm d_b.fst d.fst, vertexDist_comm d_b.snd d.fst,
    vertexDist_comm d_b.fst u, vertexDist_comm d_b.snd u]
  exact le_min
    (by linarith [(min_le_left
      ((t_b : ℝ) * W.weight d_b.edge + (W.graph.vertexDist W.weight d.fst d_b.fst).toReal)
      ((1 - (t_b : ℝ)) * W.weight d_b.edge + (W.graph.vertexDist W.weight d.fst d_b.snd).toReal))])
    (by linarith [(min_le_right
      ((t_b : ℝ) * W.weight d_b.edge + (W.graph.vertexDist W.weight d.fst d_b.fst).toReal)
      ((1 - (t_b : ℝ)) * W.weight d_b.edge + (W.graph.vertexDist W.weight d.fst d_b.snd).toReal))])

/-- Moving from a cycle-core vertex `d.fst` along a non-core dart `d` moves strictly away from
every point `b ∈ cycleCore W`: `dist b (edgePoint d t) = dist b (vertex d.fst) + t * w`. -/
private lemma dist_cycleCore_edgePoint_of_not_inCycleCore [Finite V] {d : W.graph.Dart}
    (hnot : ¬ InCycleCore W d.edge)
    (hfst : (vertex d.fst : MetricGraph W) ∈ cycleCore W)
    {b : MetricGraph W} (hb : b ∈ cycleCore W) (t : unitInterval) :
    dist b (edgePoint d t) = dist b (vertex d.fst) + (t : ℝ) * W.weight d.edge := by
  have hdb_snd := dist_cycleCore_vertex_ge_of_reachable_deleteEdges hnot hfst hb (.refl _)
  obtain ⟨d_b, t_b, hcore_b, rfl⟩ := hb
  rw [dist_edgePoint_eq_min_of_edge_ne (fun h => hnot (h ▸ hcore_b))]
  exact min_eq_left (by
    linarith [mul_le_of_le_one_left (W.dart_weight_pos d).le t.property.2,
      mul_nonneg (sub_nonneg.mpr t.property.2) (W.dart_weight_pos d).le, hdb_snd])

private lemma exists_exit_bridge_of_not_mem_cycleCore {v₀ u : V}
    (hv₀ : (vertex v₀ : MetricGraph W) ∈ cycleCore W)
    (hu : (vertex u : MetricGraph W) ∉ cycleCore W) :
    ∃ d₀ : W.graph.Dart, (vertex d₀.fst : MetricGraph W) ∈ cycleCore W ∧
      ¬ InCycleCore W d₀.edge ∧ (W.graph.deleteEdges {d₀.edge}).Reachable d₀.snd u := by
  classical
  have hdirect : ∀ n : ℕ, ∀ v : V, (vertex v : MetricGraph W) ∈ cycleCore W →
      ∀ p : W.graph.Walk v u, p.length = n →
      ∃ d₀ : W.graph.Dart, (vertex d₀.fst : MetricGraph W) ∈ cycleCore W ∧
        ¬ InCycleCore W d₀.edge ∧ (W.graph.deleteEdges {d₀.edge}).Reachable d₀.snd u := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv p hlen
      cases p with
      | nil => exact absurd hv hu
      | @cons _ b _ hadj q =>
        by_cases hall : ∀ z ∈ q.support, (vertex z : MetricGraph W) ∉ cycleCore W
        · let d₀ : W.graph.Dart := ⟨(v, b), hadj⟩
          have hnot : ¬ InCycleCore W d₀.edge := fun hcore =>
            hall b (Walk.start_mem_support q) ((vertex_mem_cycleCore_iff b).mpr
              ⟨d₀.symm, rfl, by simpa only [Dart.edge_symm] using hcore⟩)
          exact ⟨d₀, hv, hnot, reachable_deleteEdges_of_walk_notMem q fun hed =>
            hall v (Walk.fst_mem_support_of_mem_edges q hed) hv⟩
        · push Not at hall
          obtain ⟨z, hz_sup, hz_core⟩ := hall
          have hlen_lt : (q.dropUntil z hz_sup).length < n := by
            have h1 := congrArg Walk.length (q.take_spec hz_sup)
            rw [Walk.length_append] at h1
            rw [← hlen, Walk.length_cons]
            omega
          exact ih _ hlen_lt z hz_core (q.dropUntil z hz_sup) rfl
  obtain ⟨p⟩ := W.connected v₀ u
  exact hdirect p.length v₀ hv₀ p rfl

/-- Every point `z ∉ cycleCore W` is strictly separated from `cycleCore W` through some core
vertex `v`: `dist x (vertex v) + ε ≤ dist x z` for all `x ∈ cycleCore W`. -/
private lemma exists_cycleCore_vertex_separator [Finite V]
    (hne : (cycleCore W).Nonempty) {z : MetricGraph W} (hz : z ∉ cycleCore W) :
    ∃ (v : V) (ε : ℝ), (vertex v : MetricGraph W) ∈ cycleCore W ∧ 0 < ε ∧
      ∀ x ∈ cycleCore W, dist x (vertex v) + ε ≤ dist x z := by
  obtain ⟨_, d_a, _, hcore_a, rfl⟩ := hne
  have hv₀ : (vertex d_a.fst : MetricGraph W) ∈ cycleCore W :=
    (vertex_mem_cycleCore_iff _).mpr ⟨d_a, rfl, hcore_a⟩
  induction z using MetricGraph.ind with
  | vertex u =>
    obtain ⟨d₀, hd₀_fst, hd₀_not, hreach⟩ := exists_exit_bridge_of_not_mem_cycleCore hv₀ hz
    exact ⟨d₀.fst, W.weight d₀.edge, hd₀_fst, W.dart_weight_pos d₀, fun x hx =>
      dist_cycleCore_vertex_ge_of_reachable_deleteEdges hd₀_not hd₀_fst hx hreach⟩
  | edgePoint d t ht0 ht1 =>
    have hnot_d : ¬ InCycleCore W d.edge := fun h => hz ⟨d, t, h, rfl⟩
    by_cases hfst : (vertex d.fst : MetricGraph W) ∈ cycleCore W
    · exact ⟨d.fst, (t : ℝ) * W.weight d.edge, hfst, mul_pos ht0 (W.dart_weight_pos d), fun x hx =>
        (dist_cycleCore_edgePoint_of_not_inCycleCore hnot_d hfst hx t).ge⟩
    · by_cases hsnd : (vertex d.snd : MetricGraph W) ∈ cycleCore W
      · have hnot_ds : ¬ InCycleCore W d.symm.edge := by
          simpa only [Dart.edge_symm] using hnot_d
        refine ⟨d.snd, ((unitInterval.symm t : unitInterval) : ℝ) * W.weight d.symm.edge,
          hsnd, mul_pos (sub_pos.mpr ht1) (W.dart_weight_pos d.symm), fun x hx => ?_⟩
        have h := dist_cycleCore_edgePoint_of_not_inCycleCore hnot_ds hsnd hx (unitInterval.symm t)
        rw [edgePoint_symm, Dart.fst_symm] at h
        exact h.ge
      · obtain ⟨d₀, hd₀_fst, hd₀_not, hr_fst⟩ := exists_exit_bridge_of_not_mem_cycleCore hv₀ hfst
        have hne_d0 : d.edge ≠ d₀.edge := fun he => by
          rcases (dart_edge_eq_iff d d₀).mp he with rfl | hsym
          · exact hfst hd₀_fst
          · exact hsnd (hsym ▸ hd₀_fst)
        have hadj_del : (W.graph.deleteEdges {d₀.edge}).Adj d.fst d.snd :=
          ⟨d.adj, by simp [hne_d0]⟩
        have hr_snd : (W.graph.deleteEdges {d₀.edge}).Reachable d₀.snd d.snd :=
          hr_fst.trans hadj_del.reachable
        refine ⟨d₀.fst, W.weight d₀.edge, hd₀_fst, W.dart_weight_pos d₀, fun x hx => ?_⟩
        obtain ⟨d_x, t_x, hcore_x, rfl⟩ := hx
        rw [dist_edgePoint_eq_min_of_edge_ne (fun h => hnot_d (h ▸ hcore_x))]
        have h1 := dist_cycleCore_vertex_ge_of_reachable_deleteEdges hd₀_not hd₀_fst
          ⟨d_x, t_x, hcore_x, rfl⟩ hr_fst
        have h2 := dist_cycleCore_vertex_ge_of_reachable_deleteEdges hd₀_not hd₀_fst
          ⟨d_x, t_x, hcore_x, rfl⟩ hr_snd
        exact le_min
          (by linarith [mul_nonneg t.property.1 (W.dart_weight_nonneg d)])
          (by linarith [mul_nonneg (sub_nonneg.mpr t.property.2) (W.dart_weight_nonneg d)])

/-- `cycleCore W` is geodesically convex in `MetricGraph W`: every shortest path between two
points of `cycleCore W` stays inside `cycleCore W`. -/
theorem isConvex_cycleCore [Finite V] {a b : MetricGraph W}
    (ha : a ∈ cycleCore W) (hb : b ∈ cycleCore W) :
    interval a b ⊆ cycleCore W := by
  intro z hz
  by_contra hz_not
  rw [mem_interval_iff] at hz
  obtain ⟨v, ε, _, hε, hge⟩ := exists_cycleCore_vertex_separator ⟨a, ha⟩ hz_not
  have h1 := hge a ha
  have h2 := hge b hb
  linarith [dist_triangle a (vertex v) b, _root_.dist_comm z b, _root_.dist_comm (vertex v) b]

end CycleCoreGeometry

/-! ### Two-agent dart propagation and vertex propagation on the cycle core -/

section TwoAgentPropagation

variable {V : Type*} (W : WeightedGraph V) [Finite V]

private lemma sp_left [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    {f : (Fin 2 → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof) (a b a' : MetricGraph W) :
    dist a (f ![a, b]) ≤ dist a (f ![a', b]) := by
  have hupd : Function.update ![a, b] 0 a' = ![a', b] := funext fun i => by fin_cases i <;> rfl
  simpa only [hupd, Matrix.cons_val_zero] using
    (Mechanism.isStrategyProof_deterministic_iff f).mp hf_sp ![a, b] 0 a'

private lemma sp_right [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    {f : (Fin 2 → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof) (a b b' : MetricGraph W) :
    dist b (f ![a, b]) ≤ dist b (f ![a, b']) := by
  have hupd : Function.update ![a, b] 1 b' = ![a, b'] := funext fun i => by fin_cases i <;> rfl
  simpa only [hupd, Matrix.cons_val_one, Matrix.cons_val_zero] using
    (Mechanism.isStrategyProof_deterministic_iff f).mp hf_sp ![a, b] 1 b'

omit [Finite V] in
private lemma pair_unam {f : (Fin 2 → MetricGraph W) → MetricGraph W}
    (hf_unam : ∀ p ∈ cycleCore W, f (fun _ => p) = p) {p : MetricGraph W} (hp : p ∈ cycleCore W) :
    f ![p, p] = p := by
  rw [show (![p, p] : Fin 2 → MetricGraph W) = fun _ => p from
    funext fun i => by fin_cases i <;> rfl, hf_unam p hp]

/-- When two points on the same dart are closer than the distance between its endpoints, their
parameter difference times edge weight is at most that bound. -/
private lemma abs_sub_mul_weight_le_of_dist_edgePoint_le {d : W.graph.Dart} {s t : unitInterval}
    {r : ℝ} (hr : r < dist (vertex d.fst : MetricGraph W) (vertex d.snd))
    (hd : dist (edgePoint d s) (edgePoint d t) ≤ r) :
    |(s : ℝ) - t| * W.weight d.edge ≤ r := by
  have hw := (W.dart_weight_pos d).le
  have hr' : r < (W.graph.vertexDist W.weight d.fst d.snd).toReal := by rwa [dist_vertex] at hr
  have hr'' : r < (W.graph.vertexDist W.weight d.snd d.fst).toReal := by rwa [vertexDist_comm]
  rw [dist_edgePoint_edgePoint_same, vertexDist_self, vertexDist_self, ENNReal.toReal_zero,
    min_le_iff, min_le_iff, min_le_iff, min_le_iff] at hd
  rcases hd with h | ((h | h) | (h | h))
  · exact h
  · rw [add_zero] at h
    have h1 : |(s : ℝ) - t| ≤ (s : ℝ) + t := abs_sub_le_iff.mpr
      ⟨by linarith [s.property.1, t.property.1], by linarith [s.property.1, t.property.1]⟩
    linarith [mul_le_mul_of_nonneg_right h1 hw]
  · linarith [mul_nonneg s.property.1 hw, mul_nonneg (sub_nonneg.mpr t.property.2) hw]
  · linarith [mul_nonneg (sub_nonneg.mpr s.property.2) hw, mul_nonneg t.property.1 hw]
  · rw [add_zero] at h
    have h1 : |(s : ℝ) - t| ≤ (1 - (s : ℝ)) + (1 - (t : ℝ)) := abs_sub_le_iff.mpr
      ⟨by linarith [s.property.2, t.property.2], by linarith [s.property.2, t.property.2]⟩
    linarith [mul_le_mul_of_nonneg_right h1 hw]

private lemma le_half_of_mul_le {x w δ : ℝ} (hδ : 0 < δ) (hw : 16 * δ ≤ w) (h : x * w ≤ 2 * δ) :
    x ≤ 1 / 2 :=
  (mul_le_mul_iff_left₀ (show 0 < w by linarith)).mp (by linarith)

section CorePropagation

variable [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
  {f : (Fin 2 → MetricGraph W) → MetricGraph W}
  (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
  (hf_unam : ∀ p ∈ cycleCore W, f (fun _ => p) = p)
  {δ : ℝ} (hδ_pos : 0 < δ)
  (hδ_w : ∀ d' : W.graph.Dart, 16 * δ ≤ W.weight d'.edge)
  (hδ_v : ∀ u w : V, u ≠ w → 16 * δ ≤ dist (vertex u : MetricGraph W) (vertex w))

include hf_sp hf_unam hδ_pos hδ_w hδ_v

/-- Single-dart local invariance: on any subsegment `[a, b] ⊆ [0, 1]` of a cycle-core dart `d`
of length at most `δ`, a two-agent strategyproof mechanism unanimous on `cycleCore W` keeps
outcomes inside `edgePoint d '' [a, b]`. -/
private lemma single_dart_invariance {d : W.graph.Dart} (hcore : InCycleCore W d.edge)
    {a b : unitInterval} (_hab : (a : ℝ) ≤ b) (hlen : ((b : ℝ) - a) * W.weight d.edge ≤ δ)
    {u v : unitInterval} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    f ![edgePoint d u, edgePoint d v] ∈
      (fun t : Set.Icc (a : ℝ) (b : ℝ) =>
        edgePoint d ⟨t.val, a.property.1.trans t.property.1, t.property.2.trans b.property.2⟩) ''
        Set.univ := by
  have hbd : (a : ℝ) ≤ u ∧ (u : ℝ) ≤ b ∧ (a : ℝ) ≤ v ∧ (v : ℝ) ≤ b := ⟨hu.1, hu.2, hv.1, hv.2⟩
  have hw := W.dart_weight_pos d
  let ep := edgePoint d
  have hduv_le : |(u : ℝ) - v| * W.weight d.edge ≤ δ :=
    (mul_le_mul_of_nonneg_right (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) hw.le).trans hlen
  have hduv : dist (ep u) (ep v) = |(u : ℝ) - v| * W.weight d.edge :=
    dist_edgePoint_edgePoint_of_abs_sub_le_half d (le_half_of_mul_le hδ_pos (hδ_w d) (by linarith))
  set y := f ![ep u, ep v]
  have hdy_u : dist (edgePoint d u) y ≤ |(u : ℝ) - v| * W.weight d.edge :=
    (pair_unam W hf_unam ⟨d, v, hcore, rfl⟩ ▸ sp_left W hf_sp (ep u) (ep v) (ep v)).trans_eq hduv
  have hdy_v : dist (edgePoint d v) y ≤ |(u : ℝ) - v| * W.weight d.edge := (pair_unam W hf_unam
    ⟨d, u, hcore, rfl⟩ ▸ sp_right W hf_sp (ep u) (ep v) (ep u)).trans_eq
    ((_root_.dist_comm (ep v) (ep u)).trans hduv)
  have ⟨s, hy_eq⟩ : ∃ s : unitInterval, y = ep s := by
    revert hdy_u hdy_v
    induction y using MetricGraph.ind with
    | vertex w' =>
      intro hdu _
      exact (fst_eq_or_snd_eq_of_dist_vertex_edgePoint_lt (v := w') (d := d) (t := u) fun z hz => by
        linarith [_root_.dist_comm (vertex w') (ep u), hδ_v w' z hz.symm]).elim
        (fun h => ⟨0, h ▸ (edgePoint_zero d).symm⟩) fun h => ⟨1, h ▸ (edgePoint_one d).symm⟩
    | edgePoint d' t' ht'0 ht'1 =>
      intro hdu hdv
      by_cases hde : d'.edge = d.edge
      · rcases (dart_edge_eq_iff d' d).mp hde with rfl | rfl
        exacts [⟨t', rfl⟩, ⟨unitInterval.symm t', (edgePoint_symm' d t').symm⟩]
      · obtain ⟨d₀, d'', u₀, t'', hd₀, hd'', hpt_u, hpt'', hed₀, hed'', hfst, hsum⟩ :=
          exists_reorient_of_dist_edgePoint_le (Ne.symm hde)
            (fun x z hxz => by linarith [hδ_v x z hxz]) (hdu.trans hduv_le)
        have ht''0 : 0 < (t'' : ℝ) := hd''.elim (·.2 ▸ ht'0) (·.2 ▸ sub_pos.mpr ht'1)
        obtain ⟨v₀, hpt_v, hdiff⟩ :
            ∃ v₀, edgePoint d₀ v₀ = edgePoint d v ∧ |(u₀ : ℝ) - v₀| = |(u : ℝ) - v| :=
          hd₀.elim (fun ⟨h1, h2⟩ => ⟨v, h1 ▸ rfl, h2 ▸ rfl⟩) fun ⟨h1, h2⟩ =>
            ⟨unitInterval.symm v, h1 ▸ edgePoint_symm d v,
              h2 ▸ by simp only [unitInterval.coe_symm_eq, sub_sub_sub_cancel_left, abs_sub_comm]⟩
        have ⟨hw0, hw''⟩ := And.intro (W.dart_weight_pos d₀) (W.dart_weight_pos d'')
        have hwv_le : (v₀ : ℝ) * W.weight d₀.edge ≤ 2 * δ := by
          linarith [mul_le_mul_of_nonneg_right (neg_le_abs ((u₀ : ℝ) - v₀)) hw0.le,
            hdiff.symm ▸ hed₀.symm ▸ hduv_le, mul_nonneg ht''0.le hw''.le]
        have hre {t₁ : unitInterval} (h : (t₁ : ℝ) ≤ 1 / 2) := dist_edgePoint_edgePoint_of_fst_eq
          (hed₀ ▸ hed'' ▸ Ne.symm hde) hfst h (le_half_of_mul_le (x := t'') hδ_pos (hδ_w d'')
            (by linarith [mul_nonneg u₀.property.1 hw0.le]))
        rw [← hpt_u, ← hpt'', hre (le_half_of_mul_le hδ_pos (hδ_w d₀)
            (by linarith [mul_nonneg ht''0.le hw''.le])), ← hdiff, ← hed₀] at hdu
        rw [← hpt_v, ← hpt'', hre (le_half_of_mul_le hδ_pos (hδ_w d₀) hwv_le), ← hdiff,
          ← hed₀] at hdv
        rcases le_total (u₀ : ℝ) v₀ with h | h
        · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hdv
          linarith [mul_pos ht''0 hw'', mul_nonneg u₀.property.1 hw0.le]
        · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hdu
          linarith [mul_pos ht''0 hw'', mul_nonneg v₀.property.1 hw0.le]
  have hlt_v : |(u : ℝ) - v| * W.weight d.edge <
      dist (vertex d.fst : MetricGraph W) (vertex d.snd) := by linarith [hδ_v d.fst d.snd d.adj.ne]
  have hle := fun {t'} h => abs_le.mp ((mul_le_mul_iff_left₀ hw).mp
    (abs_sub_mul_weight_le_of_dist_edgePoint_le W (s := t') (t := s) hlt_v h))
  have ⟨h1, h2⟩ := And.intro (hle (hy_eq ▸ hdy_u)) (hle (hy_eq ▸ hdy_v))
  refine ⟨⟨s, ?_⟩, Set.mem_univ _, hy_eq.symm⟩
  rcases abs_cases ((u : ℝ) - v) with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Local Moulin characterization on any short subsegment `[a, b] ⊆ [0, 1]` of a cycle-core dart. -/
private lemma single_dart_moulin {d : W.graph.Dart} (hcore : InCycleCore W d.edge)
    {a b : unitInterval} (hab : (a : ℝ) ≤ b) (hlen : ((b : ℝ) - a) * W.weight d.edge ≤ δ) :
    ∃ α : ℝ, α ∈ Set.Icc (a : ℝ) (b : ℝ) ∧
      ∀ u v : unitInterval, u ∈ Set.Icc a b → v ∈ Set.Icc a b → (u : ℝ) ≤ v →
        f ![edgePoint d u, edgePoint d v] =
          edgePoint d ⟨min (max α u) v,
            le_min (le_max_of_le_right u.property.1) v.property.1,
            (min_le_right _ _).trans v.property.2⟩ := by
  have hw := W.dart_weight_pos d
  let w := W.weight d.edge
  let L : ℝ := ((b : ℝ) - a) * w
  let coord (t : Set.Icc (0 : ℝ) L) : unitInterval :=
    ⟨(a : ℝ) + (t : ℝ) / w, a.property.1.trans (by linarith [div_nonneg t.property.1 hw.le]),
      by linarith [(div_le_iff₀ hw).mpr t.property.2, b.property.2]⟩
  have hcoord_mem (t : Set.Icc (0 : ℝ) L) : coord t ∈ Set.Icc a b :=
    ⟨show (a : ℝ) ≤ (a : ℝ) + (t : ℝ) / w by linarith [div_nonneg t.property.1 hw.le],
     show (a : ℝ) + (t : ℝ) / w ≤ b by linarith [(div_le_iff₀ hw).mpr t.property.2]⟩
  let toIcc (u : unitInterval) (hu : u ∈ Set.Icc a b) : Set.Icc (0 : ℝ) L :=
    ⟨((u : ℝ) - a) * w, mul_nonneg (sub_nonneg.mpr hu.1) hw.le,
      mul_le_mul_of_nonneg_right (sub_le_sub_right (show (u : ℝ) ≤ b from hu.2) (a : ℝ)) hw.le⟩
  have hcoord_toIcc u (hu : u ∈ Set.Icc a b) : coord (toIcc u hu) = u :=
    Subtype.ext (by simp [coord, toIcc, w, hw.ne'])
  let φ : Set.Icc (0 : ℝ) L → MetricGraph W := fun t => edgePoint d (coord t)
  have hφ_iso : Isometry φ := isometry_iff_dist_eq.mpr fun t₁ t₂ => by
    have hdiff : (coord t₁ : ℝ) - coord t₂ = ((t₁ : ℝ) - t₂) / w :=
      (add_sub_add_left_eq_sub ..).trans (sub_div ..).symm
    have hhalf : |(coord t₁ : ℝ) - coord t₂| ≤ 1 / 2 := le_half_of_mul_le hδ_pos (hδ_w d) <| by
      rw [hdiff, abs_div, abs_of_pos hw, div_mul_cancel₀ _ hw.ne']
      linarith [abs_sub_le_iff.mpr (show (t₁ : ℝ) - t₂ ≤ L ∧ (t₂ : ℝ) - t₁ ≤ L from
        ⟨by linarith [t₁.property.2, t₂.property.1], by linarith [t₁.property.1, t₂.property.2]⟩)]
    change dist (edgePoint d (coord t₁)) (edgePoint d (coord t₂)) = dist t₁ t₂
    rw [dist_edgePoint_edgePoint_of_abs_sub_le_half d hhalf, hdiff, abs_div, abs_of_pos hw,
      div_mul_cancel₀ _ hw.ne', Subtype.dist_eq, Real.dist_eq]
  have hrange : ∀ x : Fin 2 → MetricGraph W, (∀ i, x i ∈ Set.range φ) → f x ∈ Set.range φ :=
    fun x hx => by
      obtain ⟨⟨t0, h0⟩, ⟨t1, h1⟩⟩ := And.intro (hx 0) (hx 1)
      have hx_eq : x = ![φ t0, φ t1] := funext fun i => by fin_cases i <;> simp [h0, h1]
      obtain ⟨s, _, hs⟩ := single_dart_invariance W hf_sp hf_unam hδ_pos hδ_w hδ_v hcore hab hlen
        (hcoord_mem t0) (hcoord_mem t1)
      let s' : unitInterval :=
        ⟨s.val, a.property.1.trans s.property.1, s.property.2.trans b.property.2⟩
      exact ⟨toIcc s' s.property, by rw [hx_eq, ← hs,
        show φ (toIcc s' s.property) = edgePoint d s' from
          congrArg (edgePoint d) (hcoord_toIcc s' s.property)]⟩
  obtain ⟨E, hE⟩ :=
    moulinScheme_of_isometry (mul_nonneg (sub_nonneg.mpr hab) hw.le) φ hφ_iso hf_sp hrange
      (by rintro _ ⟨t, rfl⟩
          exact ⟨fun _ => φ t, fun _ => ⟨t, rfl⟩, hf_unam _ ⟨d, coord t, hcore, rfl⟩⟩)
  refine ⟨(a : ℝ) + E.alpha {0} / w,
    ⟨by linarith [div_nonneg (E.mem_Icc {0}).1 hw.le],
     by linarith [(div_le_iff₀ hw).mpr (E.mem_Icc {0}).2]⟩, fun u v hu hv huv => ?_⟩
  let tu := toIcc u hu
  let tv := toIcc v hv
  have hcm : (fun i => φ (![tu, tv] i)) = ![edgePoint d u, edgePoint d v] := funext fun i => by
    fin_cases i <;> simp [φ, tu, tv, hcoord_toIcc]
  have hm := moulinScheme_finTwo_eq E ![tu, tv]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm
  rw [max_eq_right (mul_le_mul_of_nonneg_right (sub_le_sub_right huv a) hw.le : (tu : ℝ) ≤ tv),
    min_eq_right (le_max_right (E.alpha {1}) (tv : ℝ))] at hm
  refine (hcm ▸ hE ![tu, tv]).trans (congrArg (edgePoint d) (Subtype.ext ?_))
  change (a : ℝ) + (E.eval ![tu, tv] : ℝ) / w = _
  rw [hm]
  dsimp only [tu, tv, toIcc]
  rw [div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr hw.le),
    max_mul_of_nonneg _ _ (inv_nonneg.mpr hw.le), ← div_eq_mul_inv, ← div_eq_mul_inv,
    ← div_eq_mul_inv, mul_div_cancel_right₀ _ hw.ne', mul_div_cancel_right₀ _ hw.ne',
    add_min, add_max, add_sub_cancel, add_sub_cancel]

/-- If agent `0` fixes the left endpoint against one strictly interior point on a short segment
`[a, b]` of a core dart `d`, then agent `0` pulls backward throughout `[a, b]`. -/
private lemma single_dart_left_of_fixed {d : W.graph.Dart} (hcore : InCycleCore W d.edge)
    {a b c : unitInterval} (hab : (a : ℝ) ≤ b) (hlen : ((b : ℝ) - a) * W.weight d.edge ≤ δ)
    (hac : (a : ℝ) < c) (hcb : (c : ℝ) ≤ b)
    (hfix : f ![edgePoint d a, edgePoint d c] = edgePoint d a) :
    ∀ u v : unitInterval, u ∈ Set.Icc a b → v ∈ Set.Icc a b → (u : ℝ) ≤ v →
      f ![edgePoint d u, edgePoint d v] = edgePoint d u := by
  obtain ⟨α, hα, hm⟩ := single_dart_moulin W hf_sp hf_unam hδ_pos hδ_w hδ_v hcore hab hlen
  have hmin : min (max α (a : ℝ)) (c : ℝ) = (a : ℝ) :=
    congrArg Subtype.val
      (edgePoint_injective d ((hm a c ⟨le_rfl, hab⟩ ⟨hac.le, hcb⟩ hac.le).symm.trans hfix))
  have hα_eq : α = (a : ℝ) := by
    rw [max_eq_left hα.1] at hmin
    rcases le_or_gt α (c : ℝ) with hle | hgt
    · rwa [min_eq_left hle] at hmin
    · rw [min_eq_right hgt.le] at hmin
      linarith
  intro u v hu hv huv
  refine (hm u v hu hv huv).trans (congrArg (edgePoint d) (Subtype.ext ?_))
  change min (max α (u : ℝ)) (v : ℝ) = u
  rw [hα_eq, max_eq_right (show (a : ℝ) ≤ u from hu.1), min_eq_left huv]

/-- **Dart propagation**: if `f ![vertex d.fst, dartPoint d r₀] = vertex d.fst` for some positive
`r₀ ≤ δ`, then agent `0` pulls backward along the entire dart `d` with uniform step size `δ / 2`. -/
private lemma dartProp0_of_fst_fixed {d : W.graph.Dart} (hcore : InCycleCore W d.edge)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ δ)
    (hfix : f ![vertex d.fst, dartPoint d r₀] = vertex d.fst) :
    ∀ t₁ t₂ : unitInterval, (t₁ : ℝ) ≤ t₂ → ((t₂ : ℝ) - t₁) * W.weight d.edge ≤ δ / 2 →
      f ![edgePoint d t₁, edgePoint d t₂] = edgePoint d t₁ := by
  have hw := W.dart_weight_pos d
  let w := W.weight d.edge
  let s : ℝ := δ / (2 * w)
  have hs_pos : 0 < s := by positivity
  have h2s_eq : 2 * s = δ / w := show 2 * (δ / (2 * w)) = δ / w by field_simp
  let pt (x : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one x
  have hpt_val {x : ℝ} (hx : 0 ≤ x) : (pt x : ℝ) = min 1 x := max_eq_right (le_min zero_le_one hx)
  have hpt_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : (pt x : ℝ) ≤ pt y :=
    (hpt_val hx).trans_le <| (min_le_min le_rfl hxy).trans_eq (hpt_val (hx.trans hxy)).symm
  have hlen (k : ℕ) : ((pt ((k + 2 : ℕ) * s) : ℝ) - pt (k * s)) * w ≤ δ := by
    rw [hpt_val (by positivity), hpt_val (by positivity)]
    refine (mul_le_mul_of_nonneg_right (c := 2 * s) (sub_le_iff_le_add.mpr ?_) hw.le).trans_eq
      ((congrArg (· * w) h2s_eq).trans (div_mul_cancel₀ δ hw.ne'))
    rw [add_min]
    exact min_le_min (by linarith) (by simp [add_mul, add_comm])
  have hsd {a b c} :=
    single_dart_left_of_fixed (a := a) (b := b) (c := c) W hf_sp hf_unam hδ_pos hδ_w hδ_v hcore
  have hblocks (k : ℕ) : ∀ u v : unitInterval, u ∈ Set.Icc (pt (k * s)) (pt ((k + 2 : ℕ) * s)) →
      v ∈ Set.Icc (pt (k * s)) (pt ((k + 2 : ℕ) * s)) → (u : ℝ) ≤ v →
      f ![edgePoint d u, edgePoint d v] = edgePoint d u := by
    induction k with
    | zero =>
      let ur₀ : unitInterval :=
        ⟨r₀ / w, div_nonneg hr₀_pos.le hw.le, (div_le_one hw).mpr (by linarith [hδ_w d])⟩
      have h0 : pt ((0 : ℕ) * s) = 0 := Subtype.ext (by simp [hpt_val le_rfl])
      exact hsd (c := ur₀) (hpt_le (by positivity) (by cast_linarith only [hs_pos])) (hlen 0)
        ((show (pt ((0 : ℕ) * s) : ℝ) = 0 from congrArg Subtype.val h0).symm ▸ div_pos hr₀_pos hw)
        ((div_le_div_of_nonneg_right hr₀_le hw.le).trans_eq <| by
          rw [hpt_val (by positivity), show ((0 + 2 : ℕ) : ℝ) * s = 2 * s by norm_num, h2s_eq,
            min_eq_right ((div_le_one hw).mpr (by linarith [hδ_w d]))])
        (by rwa [h0, edgePoint_zero, ← dartPoint_eq_edgePoint d hr₀_pos.le (by linarith [hδ_w d])])
    | succ k ih =>
      rcases le_or_gt 1 (((k + 1 : ℕ) : ℝ) * s) with h1 | h1
      · intro u v hu hv _
        have hlo1 := (hpt_val (x := ((k + 1 : ℕ) : ℝ) * s) (by positivity)).trans (min_eq_left h1)
        rw [show u = 1 from Subtype.ext (le_antisymm u.property.2 (hlo1.symm.trans_le hu.1)),
          show v = 1 from Subtype.ext (le_antisymm v.property.2 (hlo1.symm.trans_le hv.1))]
        exact pair_unam W hf_unam ⟨d, 1, hcore, rfl⟩
      · let a := pt ((k + 1 : ℕ) * s)
        let c := pt ((k + 2 : ℕ) * s)
        have hac : (a : ℝ) < c := ((hpt_val (by positivity)).trans (min_eq_right h1.le)).trans_lt <|
          (lt_min h1 (by cast_linarith only [hs_pos])).trans_eq
            (hpt_val (x := ((k + 2 : ℕ) : ℝ) * s) (by positivity)).symm
        have hka : (pt (k * s) : ℝ) ≤ a := hpt_le (by positivity) (by cast_linarith only [hs_pos])
        exact hsd (hpt_le (by positivity) (by cast_linarith only [hs_pos])) (hlen (k + 1)) hac
          (hpt_le (by positivity) (by cast_linarith only [hs_pos]))
          (ih a c ⟨hka, hac.le⟩ ⟨hka.trans hac.le, le_rfl⟩ hac.le)
  intro t₁ t₂ ht12 hgap
  let k : ℕ := ⌊(t₁ : ℝ) / s⌋₊
  have ht1_lt := (div_lt_iff₀ hs_pos).mp (Nat.lt_floor_add_one ((t₁ : ℝ) / s))
  have hgap_s : (t₂ : ℝ) - t₁ ≤ s := ((le_div_iff₀ hw).mpr hgap).trans_eq (div_div δ 2 w)
  have hlo : (pt (k * s) : ℝ) ≤ t₁ := (hpt_val (by positivity)).trans_le <| (min_le_right _ _).trans
    ((le_div_iff₀ hs_pos).mp (Nat.floor_le (div_nonneg t₁.property.1 hs_pos.le)))
  have hhi : (t₂ : ℝ) ≤ pt ((k + 2 : ℕ) * s) :=
    (hpt_val (x := (k + 2 : ℕ) * s) (by positivity)).symm ▸
      le_min t₂.property.2 (by cast_linarith only [ht1_lt, hgap_s])
  exact hblocks k t₁ t₂ ⟨hlo, ht12.trans hhi⟩ ⟨hlo.trans ht12, hhi⟩ ht12

omit hf_unam hδ_pos in
/-- Ray-localization step at vertex `v`: if `a = dartPoint d₁ r₁` satisfies `f ![a, v] = a` and
`z = f ![a, dartPoint d₂ r₂]` stays within `C` of `a` while at least `r_lo > 0` from `v`
(with `C < r₁ + r_lo`), then `z` lies on `d₁` at offset `r_z ∈ [r_lo, r₁]`. -/
private lemma ray_outcome_bound {v : V} {d₁ d₂ : W.graph.Dart}
    (hd₁_fst : d₁.fst = v) (hd₂_fst : d₂.fst = v) (hd₁₂ : d₁.edge ≠ d₂.edge)
    {r₁ r₂ C r_lo : ℝ} (hr₁_0 : 0 ≤ r₁) (hr₂_0 : 0 ≤ r₂) (hlo_pos : 0 < r_lo)
    (hC_lt : C < r₁ + r_lo) (hr₁_le : r₁ ≤ 4 * δ) (hr₂_le : r₂ ≤ 4 * δ) (hsum_le : r₁ + C ≤ 4 * δ)
    (ha_fix : f ![dartPoint d₁ r₁, vertex v] = dartPoint d₁ r₁)
    (haz : dist (dartPoint d₁ r₁) (f ![dartPoint d₁ r₁, dartPoint d₂ r₂]) ≤ C)
    (hvz_ge : r_lo ≤ dist (vertex v : MetricGraph W) (f ![dartPoint d₁ r₁, dartPoint d₂ r₂])) :
    ∃ r_z : ℝ, r_lo ≤ r_z ∧ r_z ≤ r₁ ∧
      f ![dartPoint d₁ r₁, dartPoint d₂ r₂] = dartPoint d₁ r_z := by
  let a := dartPoint d₁ r₁
  let b := dartPoint d₂ r₂
  set z := f ![a, b]
  have hva : dist (vertex v : MetricGraph W) a = r₁ :=
    dist_vertex_dartPoint hd₁_fst hr₁_0 (by linarith [hδ_w d₁])
  have hvz_le : dist (vertex v : MetricGraph W) z ≤ r₁ + C := by
    linarith [dist_triangle (vertex v : MetricGraph W) a z]
  rcases eq_vertex_or_edgePoint_of_dist_vertex_lt (v := v) (p := z)
      (fun u hu => by linarith [hδ_v v u hu.symm]) with
    hz_v | ⟨d_z, t_z, hdz_fst, _, _, hz_eq, hvz_eq⟩
  · rw [hz_v, _root_.dist_self] at hvz_ge
    linarith
  let r_z := (t_z : ℝ) * W.weight d_z.edge
  have hrz_ge : r_lo ≤ r_z := by linarith
  have hrz_le : r_z ≤ r₁ + C := by linarith
  have hz_ray : z = dartPoint d_z r_z := hz_eq.trans (edgePoint_eq_dartPoint d_z t_z)
  have hdz_d1 : d_z.edge = d₁.edge := by_contra fun hne => by
    have h := hz_ray ▸ dist_dartPoint_of_edge_ne (hd₁_fst.trans hdz_fst.symm) (Ne.symm hne)
      (r₁ := r₁) (r₂ := r_z) hr₁_0 (by linarith [hδ_w d₁]) (by linarith) (by linarith [hδ_w d_z])
    linarith
  rw [dart_eq_of_edge_eq_of_fst_eq hdz_d1 (hdz_fst.trans hd₁_fst.symm)] at hz_ray
  have hbz_le : dist b z ≤ r₂ + r₁ := by
    have h := sp_right W hf_sp a b (vertex v)
    rwa [ha_fix, dist_dartPoint_of_edge_ne (hd₂_fst.trans hd₁_fst.symm) hd₁₂.symm hr₂_0
      (by linarith [hδ_w d₂]) hr₁_0 (by linarith [hδ_w d₁])] at h
  have hbz_eq : dist b z = r₂ + r_z :=
    hz_ray ▸ dist_dartPoint_of_edge_ne (hd₂_fst.trans hd₁_fst.symm) hd₁₂.symm hr₂_0
      (by linarith [hδ_w d₂]) (by linarith) (by linarith [hδ_w d₁])
  exact ⟨r_z, hrz_ge, by linarith, hz_ray⟩

omit hδ_pos in
/-- **Vertex propagation** (part 1): if `f ![dartPoint d₁ r, vertex v] = dartPoint d₁ r` for
`0 ≤ r ≤ δ / 2` along a dart `d₁` out of `v`, then for any other core dart `d₂` out of `v`,
`f ![vertex v, dartPoint d₂ r₂] = vertex v` for all `0 ≤ r₂ ≤ δ / 4`. -/
private lemma vertex_propagation_fixed {v : V} {d₁ d₂ : W.graph.Dart}
    (hd₁_fst : d₁.fst = v) (hd₂_fst : d₂.fst = v) (hd₁₂ : d₁.edge ≠ d₂.edge)
    (hcore₂ : InCycleCore W d₂.edge)
    (hd₁_fix : ∀ r ∈ Set.Icc 0 (δ / 2), f ![dartPoint d₁ r, vertex v] = dartPoint d₁ r)
    {r₂ : ℝ} (hr₂_0 : 0 ≤ r₂) (hr₂_le : r₂ ≤ δ / 4) :
    f ![vertex v, dartPoint d₂ r₂] = vertex v := by
  have hv_core : (vertex v : MetricGraph W) ∈ cycleCore W :=
    (vertex_mem_cycleCore_iff v).mpr ⟨d₂, hd₂_fst, hcore₂⟩
  rcases eq_or_lt_of_le hr₂_0 with rfl | hr₂_pos
  · rw [dartPoint_zero, hd₂_fst]
    exact pair_unam W hf_unam hv_core
  let b := dartPoint d₂ r₂
  set y := f ![vertex v, b]
  have hvb : dist (vertex v : MetricGraph W) b = r₂ :=
    dist_vertex_dartPoint hd₂_fst hr₂_0 (by linarith [hδ_w d₂])
  have hb_core : b ∈ cycleCore W :=
    ⟨d₂, _, hcore₂, dartPoint_eq_edgePoint d₂ hr₂_0 (by linarith [hδ_w d₂])⟩
  have hvy_le : dist (vertex v : MetricGraph W) y ≤ r₂ := by
    simpa only [pair_unam W hf_unam hb_core, hvb] using sp_left W hf_sp (vertex v) b b
  rcases eq_vertex_or_edgePoint_of_dist_vertex_lt (v := v) (p := y)
      (fun u hu => by linarith [hδ_v v u hu.symm]) with
    hy_v | ⟨d', t', hd'_fst, ht'0, _, hy_eq, hvy_eq⟩
  · exact hy_v
  exfalso
  let r_y := (t' : ℝ) * W.weight d'.edge
  have hry_pos : 0 < r_y := mul_pos ht'0 (W.dart_weight_pos d')
  have hry_le : r_y ≤ r₂ := hvy_eq.symm.le.trans hvy_le
  have hy_ray : y = dartPoint d' r_y := hy_eq.trans (edgePoint_eq_dartPoint d' t')
  by_cases hd'_d1 : d'.edge = d₁.edge
  · obtain rfl := dart_eq_of_edge_eq_of_fst_eq hd'_d1 (hd'_fst.trans hd₁_fst.symm)
    have hby := hy_ray ▸ dist_dartPoint_of_edge_ne (hd₂_fst.trans hd₁_fst.symm) hd₁₂.symm hr₂_0
      (by linarith [hδ_w d₂]) hry_pos.le (by linarith [hδ_w d'])
    have hby_le : dist b y ≤ r₂ := by
      simpa only [pair_unam W hf_unam hv_core, _root_.dist_comm b (vertex v), hvb] using
        sp_right W hf_sp (vertex v) b (vertex v)
    linarith
  · let a' := dartPoint d₁ (11 / 10 * r_y)
    let a₃ := dartPoint d₁ (4 / 5 * r_y)
    have ha'_fix : f ![a', vertex v] = a' := hd₁_fix _ ⟨by linarith, by linarith⟩
    have ha'y : dist a' y = 21 / 10 * r_y := by
      rw [hy_ray, dist_dartPoint_of_edge_ne (hd₁_fst.trans hd'_fst.symm) (Ne.symm hd'_d1)
        (by linarith) (by linarith [hδ_w d₁]) hry_pos.le (by linarith [hδ_w d'])]
      ring
    obtain ⟨r_z, hrz_ge, hrz_le, hz'_eq⟩ := ray_outcome_bound W hf_sp hδ_w hδ_v hd₁_fst hd₂_fst hd₁₂
      (r₁ := 11 / 10 * r_y) (r₂ := r₂) (C := 21 / 10 * r_y) (r_lo := 11 / 10 * r_y)
      (by linarith) hr₂_0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      ha'_fix (ha'y ▸ sp_left W hf_sp a' b (vertex v))
      (by
        simpa only [ha'_fix, a', b, dist_vertex_dartPoint hd₁_fst (r := 11 / 10 * r_y)
          (by linarith) (by linarith [hδ_w d₁])] using sp_right W hf_sp a' (vertex v) b)
    have hz'_eq_a' : f ![a', b] = a' := hz'_eq.trans (by rw [le_antisymm hrz_le hrz_ge])
    have ha₃_a' : dist a₃ a' = 3 / 10 * r_y := by
      rw [dist_dartPoint_same d₁ (by linarith) (by linarith [hδ_w d₁])
          (by linarith) (by linarith [hδ_w d₁]), abs_of_nonpos (by linarith)]
      ring
    obtain ⟨r₃, hr₃_ge, hr₃_le, _⟩ := ray_outcome_bound W hf_sp hδ_w hδ_v hd₁_fst hd₂_fst hd₁₂
      (r₁ := 4 / 5 * r_y) (r₂ := r₂) (C := 3 / 10 * r_y) (r_lo := r_y)
      (by linarith) hr₂_0 hry_pos (by linarith) (by linarith) (by linarith) (by linarith)
      (hd₁_fix _ ⟨by linarith, by linarith⟩) (ha₃_a' ▸ hz'_eq_a' ▸ sp_left W hf_sp a₃ b a')
      (hvy_eq.symm.trans_le (sp_left W hf_sp (vertex v) b a₃))
    linarith

omit hδ_pos in
/-- **Vertex propagation** (part 2, crossing a vertex): under the hypotheses of
`vertex_propagation_fixed`, `f ![dartPoint d₁ r₁, dartPoint d₂ r₂] = dartPoint d₁ r₁` for all
`0 ≤ r₁, r₂ ≤ δ / 8`. -/
private lemma vertex_propagation_cross {v : V} {d₁ d₂ : W.graph.Dart}
    (hd₁_fst : d₁.fst = v) (hd₂_fst : d₂.fst = v) (hd₁₂ : d₁.edge ≠ d₂.edge)
    (hcore₂ : InCycleCore W d₂.edge)
    (hd₁_fix : ∀ r ∈ Set.Icc 0 (δ / 2), f ![dartPoint d₁ r, vertex v] = dartPoint d₁ r)
    {r₁ r₂ : ℝ} (hr₁_0 : 0 ≤ r₁) (hr₁_le : r₁ ≤ δ / 8)
    (hr₂_0 : 0 ≤ r₂) (hr₂_le : r₂ ≤ δ / 8) :
    f ![dartPoint d₁ r₁, dartPoint d₂ r₂] = dartPoint d₁ r₁ := by
  have hv_fix := vertex_propagation_fixed W hf_sp hf_unam hδ_w hδ_v hd₁_fst hd₂_fst hd₁₂
    hcore₂ hd₁_fix hr₂_0 (by linarith)
  rcases eq_or_lt_of_le hr₁_0 with rfl | hr₁_pos
  · rwa [dartPoint_zero, hd₁_fst]
  let a := dartPoint d₁ r₁
  let b := dartPoint d₂ r₂
  have ha_fix : f ![a, vertex v] = a := hd₁_fix r₁ ⟨hr₁_0, by linarith⟩
  have hva : dist (vertex v : MetricGraph W) a = r₁ :=
    dist_vertex_dartPoint hd₁_fst hr₁_0 (by linarith [hδ_w d₁])
  obtain ⟨r_z, hrz_ge, hrz_le, hz_eq⟩ :=
    ray_outcome_bound W hf_sp hδ_w hδ_v hd₁_fst hd₂_fst hd₁₂
      (r₁ := r₁) (r₂ := r₂) (C := r₁) (r_lo := r₁) hr₁_0 hr₂_0 hr₁_pos
      (by linarith) (by linarith) (by linarith) (by linarith) ha_fix
      (by
        have h := sp_left W hf_sp a b (vertex v)
        rwa [hv_fix, _root_.dist_comm a (vertex v), hva] at h)
      (by
        have h := sp_right W hf_sp a (vertex v) b
        rwa [ha_fix, hva] at h)
  exact hz_eq.trans (by rw [le_antisymm hrz_le hrz_ge])

end CorePropagation

/-! ### Inductive dart propagation across the entire cycle core -/

/-- Darts reachable from a base cycle `c₀` by stepping between consecutive non-backtracking darts
inside `InCycleCore W`. -/
private inductive Propagated {v₀ : V} (c₀ : W.graph.Walk v₀ v₀) : W.graph.Dart → Prop
  | base {d : W.graph.Dart} : d.edge ∈ c₀.edges → Propagated c₀ d
  | step {d₁ d₂ : W.graph.Dart} : Propagated c₀ d₁ → d₁.snd = d₂.fst → d₁.edge ≠ d₂.edge →
      InCycleCore W d₂.edge → Propagated c₀ d₂

omit [Finite V] in
private lemma firstDart_edge_ne_of_cons_isPath {a b b' c : V} {hadj : W.graph.Adj a b}
    {hadj' : W.graph.Adj b b'} {q' : W.graph.Walk b' c}
    (hp : (Walk.cons hadj (Walk.cons hadj' q')).IsPath)
    (hne' : ¬ (Walk.cons hadj' q').Nil) :
    (⟨(a, b), hadj⟩ : W.graph.Dart).edge ≠ ((Walk.cons hadj' q').firstDart hne').edge := by
  intro heq
  have hnd := hp.isTrail.edges_nodup
  rw [Walk.edges_cons, Walk.edges_cons, List.nodup_cons] at hnd
  have heq' : s(a, b) = s(b, b') := by
    simpa only [Walk.firstDart, Walk.snd_cons, Dart.edge] using heq
  exact hnd.1 (heq' ▸ List.mem_cons_self ..)

omit [Finite V] in
/-- Propagation along every forward dart of a simple path `p` inside `InCycleCore W`, given a
propagated incoming dart whose edge differs from the first edge of `p`. -/
private lemma propagated_of_path_forward {v₀ : V} {c₀ : W.graph.Walk v₀ v₀} :
    ∀ {u w : V} (p : W.graph.Walk u w), p.IsPath →
      (∀ e ∈ p.edges, InCycleCore W e) →
      ∀ (d_in : W.graph.Dart), Propagated W c₀ d_in → d_in.snd = u →
        (∀ hne : ¬ p.Nil, d_in.edge ≠ (p.firstDart hne).edge) →
        ∀ d : W.graph.Dart, d ∈ p.darts → Propagated W c₀ d := by
  intro u w p hp hcore d_in hd_in hd_snd hd_ne
  induction p generalizing d_in with
  | nil => exact fun _ hd => by simp at hd
  | @cons a b c hadj q ih =>
    let d₁ : W.graph.Dart := ⟨(a, b), hadj⟩
    have hd₁_ne : d_in.edge ≠ d₁.edge := by
      simpa only [d₁, Walk.firstDart, Walk.snd_cons] using hd_ne (fun h => by cases h)
    have hd₁_prop : Propagated W c₀ d₁ :=
      Propagated.step hd_in hd_snd hd₁_ne (hcore d₁.edge (by simp [d₁]))
    intro d hd
    rw [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd'
    · exact hd₁_prop
    · cases q with
      | nil => simp at hd'
      | @cons _ b' _ hadj' q' =>
        exact ih hp.of_cons (fun e he => hcore e (List.mem_cons_of_mem _ he))
          d₁ hd₁_prop rfl (firstDart_edge_ne_of_cons_isPath W hp) d hd'

omit [Finite V] in
/-- Propagation around a cycle `c` in its forward direction starting from an incoming propagated
dart at `u` whose edge differs from `c.firstDart`. -/
private lemma propagated_of_cycle_darts {v₀ u : V} {c₀ : W.graph.Walk v₀ v₀}
    {c : W.graph.Walk u u} (hc : c.IsCycle)
    {d_in : W.graph.Dart} (hd_in : Propagated W c₀ d_in) (hd_snd : d_in.snd = u)
    (hd_ne : d_in.edge ≠ (c.firstDart hc.not_nil).edge)
    {d : W.graph.Dart} (hd : d ∈ c.darts) : Propagated W c₀ d := by
  cases c with
  | nil => exact absurd .nil hc.not_nil
  | @cons _ b _ hadj q =>
    let d₁ : W.graph.Dart := ⟨(u, b), hadj⟩
    have hd₁_prop : Propagated W c₀ d₁ := Propagated.step hd_in hd_snd
      (by simpa only [d₁, Walk.firstDart, Walk.snd_cons] using hd_ne)
      (inCycleCore_of_mem_cycle hc (by simp [d₁]))
    rw [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd'
    · exact hd₁_prop
    · refine propagated_of_path_forward W q (by simpa using hc.isPath_tail)
        (fun e he => inCycleCore_of_mem_cycle hc (List.mem_cons_of_mem _ he))
        d₁ hd₁_prop rfl (fun hne heq => ?_) d hd'
      have hnd := hc.isTrail.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnd
      have hmem : (q.firstDart hne).edge ∈ q.edges :=
        Walk.edge_mem_edges_of_mem_darts (Walk.firstDart_mem_darts hne)
      exact hnd.1 (by rwa [show s(u, b) = (q.firstDart hne).edge from heq])

omit [Finite V] in
/-- At any vertex `u` on a cycle `c`, there is an incoming cycle dart avoiding any given edge
`e₀`. -/
private lemma exists_incoming_cycle_dart_ne {v₀ u : V} {c : W.graph.Walk v₀ v₀}
    (hc : c.IsCycle) (hu : u ∈ c.support) (e₀ : Sym2 V) :
    ∃ d : W.graph.Dart, d.snd = u ∧ d.edge ∈ c.edges ∧ d.edge ≠ e₀ := by
  classical
  let cu := c.rotate u hu
  have hcu : cu.IsCycle := (c.isCycle_rotate hu).mpr hc
  have hperm : cu.edges.Perm c.edges := (c.rotate_edges u hu).perm
  let d₁ : W.graph.Dart := ⟨(cu.snd, u), (cu.adj_snd hcu.not_nil).symm⟩
  let d₂ : W.graph.Dart := ⟨(cu.penultimate, u), cu.adj_penultimate hcu.not_nil⟩
  have h1_mem : d₁.edge ∈ c.edges := hperm.mem_iff.mp <| by
    change s(cu.snd, u) ∈ cu.edges
    rw [Sym2.eq_swap]
    cases hcu_eq : cu with
    | nil => exact absurd (hcu_eq ▸ Walk.Nil.nil) hcu.not_nil
    | cons _ _ => simp
  have h2_mem : d₂.edge ∈ c.edges := hperm.mem_iff.mp <| by
    change s(cu.penultimate, u) ∈ cu.edges
    rw [← List.mem_reverse, ← Walk.edges_reverse, ← Walk.snd_reverse, Sym2.eq_swap]
    have hrev_nn : ¬ cu.reverse.Nil := by simpa using hcu.not_nil
    cases hrev_eq : cu.reverse with
    | nil => exact absurd (hrev_eq ▸ Walk.Nil.nil) hrev_nn
    | cons _ _ => simp
  have h12 : d₁.edge ≠ d₂.edge := fun heq => by
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hcu.snd_ne_penultimate h
    · exact (cu.adj_snd hcu.not_nil).ne h.symm
  by_cases h : d₁.edge = e₀
  · exact ⟨d₂, rfl, h2_mem, fun he => h12 (h.trans he.symm)⟩
  · exact ⟨d₁, rfl, h1_mem, h⟩

omit [Finite V] in
private lemma mem_darts_or_reverse_of_mem_edges {u v : V} (p : W.graph.Walk u v)
    {d : W.graph.Dart} (hd : d.edge ∈ p.edges) : d ∈ p.darts ∨ d ∈ p.reverse.darts := by
  obtain ⟨d₀, hd₀_mem, hd₀_edge⟩ := List.mem_map.mp hd
  rcases (dart_edge_eq_iff d d₀).mp hd₀_edge.symm with rfl | rfl
  · exact Or.inl hd₀_mem
  · exact Or.inr (Walk.darts_reverse p ▸ List.mem_reverse.mpr (List.mem_map.mpr ⟨d₀, hd₀_mem, rfl⟩))

omit [Finite V] in
/-- Propagates to every dart of a cycle `c` from any vertex `b ∈ c.support` having a propagated
incoming dart avoiding each edge of `c`. -/
private lemma propagated_of_mem_cycle_at {v₀ v₁ b : V} {c₀ : W.graph.Walk v₀ v₀}
    {c : W.graph.Walk v₁ v₁} (hc : c.IsCycle) (hb : b ∈ c.support)
    (hin : ∀ e₀ ∈ c.edges, ∃ d_in : W.graph.Dart,
      Propagated W c₀ d_in ∧ d_in.snd = b ∧ d_in.edge ≠ e₀)
    {d' : W.graph.Dart} (hd' : d'.edge ∈ c.edges) : Propagated W c₀ d' := by
  classical
  let cb := c.rotate b hb
  have hcb : cb.IsCycle := (c.isCycle_rotate hb).mpr hc
  have hperm : cb.edges.Perm c.edges := (c.rotate_edges b hb).perm
  rcases mem_darts_or_reverse_of_mem_edges W cb (hperm.mem_iff.mpr hd') with hfwd | hbwd
  · have hmem : (cb.firstDart hcb.not_nil).edge ∈ c.edges :=
      hperm.mem_iff.mp (Walk.edge_mem_edges_of_mem_darts (Walk.firstDart_mem_darts hcb.not_nil))
    obtain ⟨d_in, hp, hsnd, hne⟩ := hin _ hmem
    exact propagated_of_cycle_darts W hcb hp hsnd hne hfwd
  · have hcb_rev : cb.reverse.IsCycle := hcb.reverse
    have hmem : (cb.reverse.firstDart hcb_rev.not_nil).edge ∈ c.edges := by
      have h1 : (cb.reverse.firstDart hcb_rev.not_nil).edge ∈ cb.reverse.edges :=
        Walk.edge_mem_edges_of_mem_darts (Walk.firstDart_mem_darts hcb_rev.not_nil)
      rw [Walk.edges_reverse, List.mem_reverse] at h1
      exact hperm.mem_iff.mp h1
    obtain ⟨d_in, hp, hsnd, hne⟩ := hin _ hmem
    exact propagated_of_cycle_darts W hcb_rev hp hsnd hne hbwd

omit [Finite V] in
/-- Every dart of every cycle `c` in `W.graph` is `Propagated W c₀` (in both orientations). -/
private lemma propagated_of_mem_cycle {v₀ v₁ : V} {c₀ : W.graph.Walk v₀ v₀} (hc₀ : c₀.IsCycle)
    {c : W.graph.Walk v₁ v₁} (hc : c.IsCycle) {d : W.graph.Dart} (hd : d.edge ∈ c.edges) :
    Propagated W c₀ d := by
  classical
  have hmin : ∀ n : ℕ, ∀ (a b : V), a ∈ c₀.support → b ∈ c.support →
      ∀ p : W.graph.Walk a b, p.length = n →
      ∀ (d' : W.graph.Dart), d'.edge ∈ c.edges → Propagated W c₀ d' := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b ha hb p hlen d' hd'
      cases p with
      | nil =>
        refine propagated_of_mem_cycle_at W hc hb (fun e₀ _ => ?_) hd'
        obtain ⟨d_in, hsnd, hmem, hne⟩ := exists_incoming_cycle_dart_ne W hc₀ ha e₀
        exact ⟨d_in, Propagated.base hmem, hsnd, hne⟩
      | @cons _ x _ hadj q =>
        by_cases hpath : (Walk.cons hadj q).IsPath
        · by_cases hx0 : ∃ z ∈ q.support, z ∈ c₀.support
          · obtain ⟨z, hz_sup, hz_c0⟩ := hx0
            exact ih _ (by
              have h1 := congrArg Walk.length (q.take_spec hz_sup)
              rw [Walk.length_append] at h1
              rw [← hlen, Walk.length_cons]
              omega) z b hz_c0 hb (q.dropUntil z hz_sup) rfl d' hd'
          · by_cases hxc : ∃ z ∈ (Walk.cons hadj q).support, z ≠ b ∧ z ∈ c.support
            · obtain ⟨z, hz_sup, hzb, hz_c⟩ := hxc
              exact ih _ (by
                have h1 := congrArg Walk.length ((Walk.cons hadj q).take_spec hz_sup)
                rw [Walk.length_append] at h1
                cases hd_eq : (Walk.cons hadj q).dropUntil z hz_sup with
                | nil => exact absurd rfl hzb
                | cons _ _ =>
                  rw [hd_eq, Walk.length_cons] at h1
                  omega) a z ha hz_c ((Walk.cons hadj q).takeUntil z hz_sup) rfl d' hd'
            · let p := Walk.cons hadj q
              have hp_nn : ¬ p.Nil := by simp [p]
              obtain ⟨d_in, hd_in_snd, hd_in_mem, hd_in_ne⟩ :=
                exists_incoming_cycle_dart_ne W hc₀ ha (p.firstDart hp_nn).edge
              have hall_p := propagated_of_path_forward W p hpath
                (fun e he => ⟨a, b, c₀.rotate a ha, c.rotate b hb, p,
                  (c₀.isCycle_rotate ha).mpr hc₀, (c.isCycle_rotate hb).mpr hc, hpath, he⟩)
                d_in (Propagated.base hd_in_mem) hd_in_snd fun _ => hd_in_ne
              have hrev_nn : ¬ p.reverse.Nil := by simp [p]
              let d_last : W.graph.Dart := (p.reverse.firstDart hrev_nn).symm
              have hdl_dart : d_last ∈ p.darts := by
                obtain ⟨d₀, hd₀, heq⟩ := List.mem_map.mp (List.mem_reverse.mp
                  (Walk.darts_reverse p ▸ Walk.firstDart_mem_darts hrev_nn))
                rwa [show d_last = d₀ by simp [d_last, ← heq]]
              have hdl_snd : d_last.snd = b := by simp [d_last, Walk.firstDart]
              exact propagated_of_mem_cycle_at W hc hb (fun e₀ he₀ =>
                ⟨d_last, hall_p d_last hdl_dart, hdl_snd, fun h => hxc ⟨d_last.fst,
                  Walk.fst_mem_support_of_mem_edges p (List.mem_map.mpr ⟨_, hdl_dart, rfl⟩),
                  hdl_snd ▸ d_last.adj.ne, Walk.fst_mem_support_of_mem_edges c (h ▸ he₀)⟩⟩) hd'
        · let p' := Walk.cons hadj q
          exact ih p'.bypass.length (lt_of_le_of_ne (hlen ▸ p'.length_bypass_le_length) fun heq =>
            hpath <| Walk.IsPath.mk' <| p'.support_bypass_sublist_support.eq_of_length
              (by simp only [Walk.length_support, p', hlen, heq]) ▸ p'.bypass_isPath.support_nodup)
            a b ha hb p'.bypass rfl d' hd'
  obtain ⟨p⟩ := W.connected v₀ v₁
  exact hmin p.length v₀ v₁ (Walk.start_mem_support c₀) (Walk.start_mem_support c) p rfl d hd

omit [Finite V] in
/-- **Completeness of propagation**: every dart whose edge lies in `InCycleCore W` is
`Propagated W c₀`. -/
private lemma propagated_of_inCycleCore {v₀ : V} {c₀ : W.graph.Walk v₀ v₀} (hc₀ : c₀.IsCycle)
    {d : W.graph.Dart} (hcore : InCycleCore W d.edge) : Propagated W c₀ d := by
  classical
  obtain ⟨u, v, c₁, c₂, p, hc₁, hc₂, hp, hdp⟩ := hcore
  have run_from : ∀ {a b : V} (ca : W.graph.Walk a a) (cb : W.graph.Walk b b)
      (q : W.graph.Walk a b), ca.IsCycle → cb.IsCycle → q.IsPath → d ∈ q.darts →
      Propagated W c₀ d := by
    intro a b ca cb q hca hcb hq hdq
    have hq_ne : ¬ q.Nil := by
      cases q with
      | nil => simp at hdq
      | cons _ _ => exact fun h => by cases h
    obtain ⟨d_in, hsnd, hmem, hne⟩ :=
      exists_incoming_cycle_dart_ne W hca (Walk.start_mem_support ca) (q.firstDart hq_ne).edge
    exact propagated_of_path_forward W q hq (fun e he => ⟨a, b, ca, cb, q, hca, hcb, hq, he⟩)
      d_in (propagated_of_mem_cycle W hc₀ hca hmem) hsnd (fun _ => hne) d hdq
  rcases mem_darts_or_reverse_of_mem_edges W p hdp with hfwd | hbwd
  · exact run_from c₁ c₂ p hc₁ hc₂ hp hfwd
  · exact run_from c₂ c₁ p.reverse hc₂ hc₁ hp.reverse hbwd

/-- **Uniform local dictatorship on `cycleCore W`**: if agent `0` dictates on a shortest cycle
`c₀`, then there is a uniform `δ₀ > 0` such that `f ![a, b] = a` for all `a, b ∈ cycleCore W`
with `dist a b ≤ δ₀`. -/
private lemma exists_local_dictator_cycleCore
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    {v₀ : V} {c₀ : W.graph.Walk v₀ v₀} (hs : IsShortestCycle W c₀)
    {f : (Fin 2 → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_unam : ∀ p ∈ cycleCore W, f (fun _ => p) = p)
    (hdict0 : ∀ a ∈ Set.range (circleMap hs.1), ∀ b ∈ Set.range (circleMap hs.1), f ![a, b] = a) :
    ∃ δ₀ > 0, ∀ a ∈ cycleCore W, ∀ b ∈ cycleCore W, dist a b ≤ δ₀ → f ![a, b] = a := by
  obtain ⟨wmin, hwmin_pos, hwmin⟩ := exists_min_dart_weight (c₀.firstDart hs.1.not_nil)
  obtain ⟨vmin, hvmin_pos, hvmin⟩ := exists_pos_le_dist_vertex (W := W)
  let δ : ℝ := min (wmin / 16) (vmin / 16)
  have hδ_pos : 0 < δ := by positivity
  have hδ_w (d' : W.graph.Dart) : 16 * δ ≤ W.weight d'.edge := by
    linarith [min_le_left (wmin / 16) (vmin / 16), hwmin d']
  have hδ_v (u w : V) (huw : u ≠ w) : 16 * δ ≤ dist (vertex u : MetricGraph W) (vertex w) := by
    linarith [min_le_right (wmin / 16) (vmin / 16), hvmin u w huw]
  let Step (d : W.graph.Dart) : Prop := ∀ t₁ t₂ : unitInterval, (t₁ : ℝ) ≤ t₂ →
    ((t₂ : ℝ) - t₁) * W.weight d.edge ≤ δ / 2 → f ![edgePoint d t₁, edgePoint d t₂] = edgePoint d t₁
  have hfix_symm d (hstep : Step d) r (hr : r ∈ Set.Icc 0 (δ / 2)) :
      f ![dartPoint d.symm r, vertex d.snd] = dartPoint d.symm r := by
    have hw := W.dart_weight_pos d
    let t : unitInterval := ⟨r / W.weight d.symm.edge, div_nonneg hr.1 (Dart.edge_symm d ▸ hw.le),
      (div_le_one (Dart.edge_symm d ▸ hw)).mpr (Dart.edge_symm d ▸ by linarith [hr.2, hδ_w d])⟩
    have hu_eq := (edgePoint_symm' d t).trans
      (dartPoint_eq_edgePoint d.symm hr.1 (Dart.edge_symm d ▸ by linarith [hr.2, hδ_w d])).symm
    simpa only [hu_eq, edgePoint_one] using
      hstep (unitInterval.symm t) 1 (unitInterval.symm t).property.2
        (by simpa only [Set.Icc.coe_one, unitInterval.coe_symm_eq, t, Dart.edge_symm,
          sub_sub_cancel, div_mul_cancel₀ _ hw.ne'] using hr.2)
  have hsound d (hprop : Propagated W c₀ d) : Step d := by
    induction hprop with
    | @base d hm => exact fun t₁ t₂ _ _ => hdict0 _ (edgePoint_mem_range_circleMap hs.1 hm t₁) _
                      (edgePoint_mem_range_circleMap hs.1 hm t₂)
    | @step d₁ d₂ _ h12_snd h12_ne hcore₂ ih₁ =>
      exact dartProp0_of_fst_fixed W hf_sp hf_unam (by positivity) hδ_w hδ_v hcore₂ (by positivity)
        (by linarith) <| h12_snd ▸ vertex_propagation_fixed W hf_sp hf_unam hδ_w hδ_v
          (v := d₁.snd) (d₁ := d₁.symm) (d₂ := d₂) rfl h12_snd.symm
          (by simpa only [Dart.edge_symm] using h12_ne) hcore₂ (hfix_symm d₁ ih₁)
          (r₂ := δ / 4) (by linarith) le_rfl
  have hall_dart d hcore := hsound d (propagated_of_inCycleCore W hs.1 hcore)
  refine ⟨δ / 8, by positivity, ?_⟩
  rintro _ ⟨d_a, t_a, hcore_a, rfl⟩ _ ⟨d_b, t_b, hcore_b, rfl⟩ hdab
  by_cases he : d_a.edge = d_b.edge
  · obtain ⟨u_b, hub_eq⟩ : ∃ u_b : unitInterval, edgePoint d_b t_b = edgePoint d_a u_b :=
      ((dart_edge_eq_iff d_b d_a).mp he.symm).elim (fun h => ⟨t_b, h ▸ rfl⟩)
        fun h => ⟨unitInterval.symm t_b, h ▸ (edgePoint_symm' d_a t_b).symm⟩
    rw [hub_eq] at hdab ⊢
    have hdiff_le := abs_sub_mul_weight_le_of_dist_edgePoint_le W
      (by linarith [hδ_v d_a.fst d_a.snd d_a.adj.ne]) hdab
    rcases le_total (t_a : ℝ) u_b with hle | hle
    · exact hall_dart d_a hcore_a t_a u_b hle
        (by linarith [((abs_of_nonpos (sub_nonpos.mpr hle)).trans (neg_sub _ _)) ▸ hdiff_le])
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdiff_le
      simpa only [edgePoint_symm] using hall_dart d_a.symm ((Dart.edge_symm d_a).symm ▸ hcore_a)
        (unitInterval.symm t_a) (unitInterval.symm u_b) (sub_le_sub_left hle 1) (by
          simpa only [unitInterval.coe_symm_eq, Dart.edge_symm, sub_sub_sub_cancel_left] using
            hdiff_le.trans (by linarith))
  · obtain ⟨d₁, d₂, u₁, u₂, _, _, h1_ep, h2_ep, h1_edge, h2_edge, h12_fst, hsum⟩ :=
      exists_reorient_of_dist_edgePoint_le he (fun u w huw => by linarith [hδ_v u w huw]) hdab
    have hu1 := mul_nonneg u₁.property.1 (W.dart_weight_pos d₁).le
    have hu2 := mul_nonneg u₂.property.1 (W.dart_weight_pos d₂).le
    rw [← h1_ep, ← h2_ep, edgePoint_eq_dartPoint d₁ u₁, edgePoint_eq_dartPoint d₂ u₂]
    exact vertex_propagation_cross W hf_sp hf_unam hδ_w hδ_v rfl h12_fst.symm
      (h1_edge ▸ h2_edge ▸ he) (h2_edge ▸ hcore_b) (fun r hr => Dart.symm_symm d₁ ▸
        hfix_symm d₁.symm (hall_dart d₁.symm ((Dart.edge_symm d₁).symm ▸ h1_edge ▸ hcore_a)) r hr)
      hu1 (by linarith) hu2 (by linarith)

/-! ### Global two-agent dictatorship on `cycleCore W` by distance induction -/

private lemma finTwo_cycleCoreDictator_of_agent0
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    {v₀ : V} {c₀ : W.graph.Walk v₀ v₀} (hs : IsShortestCycle W c₀)
    {f : (Fin 2 → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_unam : ∀ p ∈ cycleCore W, f (fun _ => p) = p)
    (hdict0 : ∀ a ∈ Set.range (circleMap hs.1), ∀ b ∈ Set.range (circleMap hs.1), f ![a, b] = a) :
    ∀ a ∈ cycleCore W, ∀ b ∈ cycleCore W, f ![a, b] = a := by
  obtain ⟨δ₀, hδ₀_pos, hloc⟩ := exists_local_dictator_cycleCore W hs hf_sp hf_unam hdict0
  obtain ⟨vmin, hvmin_pos, hvmin⟩ := exists_pos_le_dist_vertex (W := W)
  let η : ℝ := min (δ₀ / 2) (vmin / 2)
  have hη_pos : 0 < η := by positivity
  have hη_δ : η ≤ δ₀ / 2 := min_le_left _ _
  have hη_v (u w : V) (huw : u ≠ w) : 2 * η ≤ dist (vertex u : MetricGraph W) (vertex w) := by
    linarith [min_le_right (δ₀ / 2) (vmin / 2), hvmin u w huw]
  let C := cycleCore W
  have hstep (R : ℝ) (hR_ge : δ₀ ≤ R)
      (hQR : ∀ a ∈ C, ∀ b ∈ C, dist a b ≤ R → f ![a, b] = a) :
      ∀ a ∈ C, ∀ b ∈ C, dist a b ≤ R + η / 2 → f ![a, b] = a := by
    have hcore_close a b (ha : a ∈ C) (hb : b ∈ C) (hgt : R < dist a b) (hle : dist a b ≤ R + η) :
        dist a (f ![a, b]) ≤ dist a b - R ∧ (f ![a, b] ∈ C → f ![a, b] = a) := by
      obtain ⟨a₁, ha₁_int, ha₁_d1, ha₁_d2⟩ :=
        exists_mem_interval_dist_eq a b ⟨sub_nonneg.mpr hgt.le, by linarith⟩
      have hay : dist a (f ![a, b]) ≤ dist a b - R := by
        simpa only [hQR a₁ (isConvex_cycleCore ha hb ha₁_int) b hb (by linarith), ha₁_d1] using
          sp_left W hf_sp a b a₁
      refine ⟨hay, fun hy_core => dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)⟩
      simpa only [hloc a ha (f ![a, b]) hy_core (by linarith), _root_.dist_self] using
        sp_right W hf_sp a (f ![a, b]) b
    have hvert (v : V) (hv : (vertex v : MetricGraph W) ∈ C) {b : MetricGraph W} (hb : b ∈ C)
        (hdb : dist (vertex v : MetricGraph W) b ≤ R + η) : f ![vertex v, b] = vertex v := by
      rcases le_or_gt (dist (vertex v : MetricGraph W) b) R with hle | hgt
      · exact hQR _ hv b hb hle
      · obtain ⟨hvy, hy_ok⟩ := hcore_close (vertex v) b hv hb hgt hdb
        by_cases hy_core : f ![vertex v, b] ∈ C
        · exact hy_ok hy_core
        · obtain ⟨v', ε, _, hε, hge⟩ := exists_cycleCore_vertex_separator ⟨b, hb⟩ hy_core
          obtain rfl : v' = v := by_contra fun hne => by
            linarith [hge (vertex v) hv, hη_v v v' (Ne.symm hne)]
          have hby : dist b (f ![vertex v', b]) ≤ dist b (vertex v') := by
            simpa only [pair_unam W hf_unam hv] using sp_right W hf_sp (vertex v') b (vertex v')
          linarith [hge b hb]
    intro a ha b hb hdb
    rcases le_or_gt (dist a b) R with hle | hgt
    · exact hQR a ha b hb hle
    · obtain ⟨hay, hy_ok⟩ := hcore_close a b ha hb hgt (by linarith)
      by_cases hy_core : f ![a, b] ∈ C
      · exact hy_ok hy_core
      · obtain ⟨v, ε, hv_core, hε, hge⟩ := exists_cycleCore_vertex_separator ⟨a, ha⟩ hy_core
        have hav := hge a ha
        have hsp := sp_left W hf_sp a b (vertex v)
        have hvb : dist (vertex v : MetricGraph W) b ≤ R + η := by
          linarith [dist_triangle (vertex v : MetricGraph W) a b,
            _root_.dist_comm (vertex v : MetricGraph W) a]
        rw [hvert v hv_core hb hvb] at hsp
        linarith
  have hind (k : ℕ) : ∀ a ∈ C, ∀ b ∈ C, dist a b ≤ δ₀ + (k : ℝ) * (η / 2) → f ![a, b] = a := by
    induction k with
    | zero => exact fun a ha b hb hd => hloc a ha b hb (by simpa using hd)
    | succ k ih =>
      exact fun a ha b hb hd => hstep (δ₀ + (k : ℝ) * (η / 2))
        (by linarith [mul_nonneg (Nat.cast_nonneg k) (show 0 ≤ η / 2 by positivity)]) ih a ha b hb
        (by cast_linarith only [hd])
  intro a ha b hb
  obtain ⟨k, hk⟩ := exists_nat_gt ((dist a b - δ₀) / (η / 2))
  exact hind k a ha b hb (by linarith [(div_lt_iff₀ (by positivity : 0 < η / 2)).mp hk])

/-- Two-agent dictatorship on the entire cycle core `cycleCore W` of any finite non-acyclic metric
graph `MetricGraph W`. -/
private lemma finTwo_cycleCoreDictator
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    (hcyc : ¬ W.graph.IsAcyclic)
    {f : (Fin 2 → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_unam : ∀ p ∈ cycleCore W, f (fun _ => p) = p) :
    ∃ k : Fin 2, ∀ a ∈ cycleCore W, ∀ b ∈ cycleCore W, f ![a, b] = ![a, b] k := by
  obtain ⟨v₀, c₀, hs⟩ := exists_isShortestCycle (W := W) hcyc
  obtain ⟨k, hk⟩ := finTwo_cycleDictator_of_isShortestCycle W hs hf_sp
    (fun p hp => hf_unam p (range_circleMap_subset_cycleCore hs.1 hp))
  fin_cases k
  · exact ⟨0, finTwo_cycleCoreDictator_of_agent0 W hs hf_sp hf_unam hk⟩
  · let f_swap : (Fin 2 → MetricGraph W) → MetricGraph W := fun x => f ![x 1, x 0]
    have hsp_s : (Mechanism.deterministic f_swap).IsStrategyProof := by
      rw [Mechanism.isStrategyProof_deterministic_iff]
      intro x j z
      fin_cases j
      · simpa only [f_swap, Fin.zero_eta, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] using sp_right W hf_sp (x 1) (x 0) z
      · simpa only [f_swap, Fin.mk_one, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] using sp_left W hf_sp (x 1) (x 0) z
    have hres := finTwo_cycleCoreDictator_of_agent0 W hs hsp_s
      (fun p hp => pair_unam W hf_unam hp) (fun a ha b hb => hk b hb a ha)
    exact ⟨1, fun a ha b hb => hres b hb a ha⟩

end TwoAgentPropagation

/-! ### Main theorems: Schummer–Vohra (2002) Theorem 2 on arbitrary cycles -/

section MainTheorems

variable {V : Type*} (W : WeightedGraph V) [Finite V]

private lemma exists_two_distinct_in_cycleCore (hcyc : ¬ W.graph.IsAcyclic) :
    ∃ p₀ p₁ : MetricGraph W, p₀ ∈ cycleCore W ∧ p₁ ∈ cycleCore W ∧ p₀ ≠ p₁ := by
  obtain ⟨v₀, c₀, hs⟩ := exists_isShortestCycle (W := W) hcyc
  let d := c₀.firstDart hs.1.not_nil
  have hd_mem : d.edge ∈ c₀.edges :=
    Walk.edge_mem_edges_of_mem_darts (Walk.firstDart_mem_darts hs.1.not_nil)
  have hd_core : InCycleCore W d.edge := inCycleCore_of_mem_cycle hs.1 hd_mem
  refine ⟨vertex d.fst, vertex d.snd, ⟨d, 0, hd_core, (edgePoint_zero d).symm⟩,
    ⟨d, 1, hd_core, (edgePoint_one d).symm⟩, fun h => d.adj.ne (vertex_injective h)⟩

/-- **Cycle-core dictatorship**: on any finite connected non-acyclic metric graph `MetricGraph W`,
every deterministic strategyproof onto facility-location mechanism acts as a dictatorship on the
entire cycle core `cycleCore W` (the union of all cycles and all simple paths connecting cycles).
-/
theorem exists_cycleCoreDictator
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    (hcyc : ¬ W.graph.IsAcyclic)
    {ι : Type*} [Finite ι] [Nonempty ι] [DecidableEq ι]
    {f : (ι → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_onto : Function.Surjective f) :
    ∃ i₀ : ι, ∀ x : ι → MetricGraph W, (∀ i, x i ∈ cycleCore W) → f x = x i₀ :=
  exists_dictator_on_of_finTwo (exists_two_distinct_in_cycleCore W hcyc)
    (fun _ hg_sp hg_unam => finTwo_cycleCoreDictator W hcyc hg_sp hg_unam)
    hf_sp (fun p _ => unanimous_of_surjective_isStrategyProof hf_sp hf_onto p)

/-- **Simultaneous arbitrary-cycle dictatorship** ([SchummerVohra2002], Theorem 2, strengthened to
a single shared dictator): on any finite connected non-acyclic metric graph `MetricGraph W`, there
is a single agent `i₀` who simultaneously dictates on **every** cycle `c.IsCycle` in `W.graph`. -/
theorem exists_cycleDictator_forall
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    (hcyc : ¬ W.graph.IsAcyclic)
    {ι : Type*} [Finite ι] [Nonempty ι] [DecidableEq ι]
    {f : (ι → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_onto : Function.Surjective f) :
    ∃ i₀ : ι, ∀ {v₀ : V} {c : W.graph.Walk v₀ v₀} (hc : c.IsCycle),
      ∀ x : ι → MetricGraph W, (∀ i, x i ∈ Set.range (circleMap hc)) → f x = x i₀ := by
  obtain ⟨i₀, hi₀⟩ := exists_cycleCoreDictator W hcyc hf_sp hf_onto
  exact ⟨i₀, fun hc x hx => hi₀ x fun i => range_circleMap_subset_cycleCore hc (hx i)⟩

/-- **Schummer–Vohra cycle dictatorship theorem** ([SchummerVohra2002], Theorem 2, Section 4,
p. 21 of the January 2001 author preprint; [SchummerVohra2007], §10.6, p. 263): for **any**
cycle `c.IsCycle` (not necessarily shortest) in a finite connected metric graph `MetricGraph W`,
every deterministic strategyproof and onto facility-location mechanism acts as a dictatorship on
the points of `c`. -/
theorem exists_cycleDictator
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    {v₀ : V} {c : W.graph.Walk v₀ v₀} (hc : c.IsCycle)
    {ι : Type*} [Finite ι] [Nonempty ι] [DecidableEq ι]
    {f : (ι → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_onto : Function.Surjective f) :
    ∃ i₀ : ι, ∀ x : ι → MetricGraph W,
      (∀ i, x i ∈ Set.range (circleMap hc)) → f x = x i₀ := by
  have hcyc : ¬ W.graph.IsAcyclic := fun h => h c hc
  obtain ⟨i₀, hi₀⟩ := exists_cycleDictator_forall W hcyc hf_sp hf_onto
  exact ⟨i₀, hi₀ hc⟩

end MainTheorems

end Cslib.GameTheory.FacilityLocation

