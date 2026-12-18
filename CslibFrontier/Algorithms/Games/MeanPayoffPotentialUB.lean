/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.WithBot

import CslibFrontier.Foundations.Data.List.ArgMin
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.List
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mean-Payoff Game Positional Progress Measures and 1-Player Potential Duality

This module formalizes finite sink-free deterministic 1-player and 2-player mean-payoff games
(MPGs) with bounded integer edge weights (`|w| ≤ W`) via capped `WithTop ℕ` energy progress
measures, monotone single-vertex lifting, 1-player Karp cycle-mean exactness, Bellman–Ford integer
potential duality, and rational threshold scaling (`w ↦ q * w - p`).

## Scope and model notes

* **Positional Player-0 progress measures (not full 2-player determinacy).** On two-player arenas
  `MeanPayoffGame n` (`Fin n`, `List (Edge n)` with `edges_nonempty`, `|w| ≤ W`), we prove soundness
  and completeness of small energy progress measures `g : Fin n → WithTop ℕ` capped at
  `G.cap = (n - 1) * W` (adapting [BrimEtAl2011, Section 3], which caps at
  `M_G = ∑_v max({0} ∪ {-w(v, v')})`; here `|w| ≤ W` bounds every simple-path drop by
  `(n - 1) * W`) with respect to **positional** Player-0 strategies `σ : Fin n → Edge n`. Player-1
  counter-strategy extraction on `{u | leastProgressMeasure G u = ⊤}`, history-dependent strategies,
  and polynomial-time solvability (`MPG ∈ P` remains open) are not formalized here.
* **Combinatorial lift-count and lifted out-degree bounds (not machine runtime).** The reference
  fixed-point computation `leastProgressMeasure` scans `Fin n` to pick an inconsistent vertex at
  each step rather than maintaining the worklist and predecessor counters of [BrimEtAl2011].
  Accordingly, `liftedOutDegreeSum G = ∑_{u ∈ liftTrace G} deg⁺(u)` is the combinatorial sum of
  outgoing degrees of lifted vertices—bounded by `|E| * ((n - 1) * W + 1)` in general (equal to
  `|E|` at `W = 0`) and by `|E| * (n - 1) * W` when Player 0 wins from every vertex—not a
  `WordRAM` or `MultiTapeTM` running-time bound.
* **Sink-free reversed-walk Karp formula and `(n - 1)`-round Bellman–Ford duality.** Whereas
  [Karp1978] states the minimum cycle mean using minimum length-`k` edge progressions *from* a fixed
  source on a strongly connected digraph, `karpMinCycleMean` uses minimum length-`k` walks
  *starting* at each `u : Fin n` on a sink-free multidigraph (`edges_nonempty`), avoiding any
  strong-connectivity assumption, and pairs it with `(n - 1)`-round Bellman–Ford potential duality
  [Bellman1958] [CLRS2009, Sections 24.1 and 24.4] and rational threshold scaling
  [ZwickPaterson1996] [BrimEtAl2011].

## Main definitions

* `Cslib.Algorithms.Games.MeanPayoff.Player`: two-player partition (`zero` / `one`).
* `Cslib.Algorithms.Games.MeanPayoff.Edge`: weighted directed edge on `Fin n`.
* `Cslib.Algorithms.Games.MeanPayoff.MeanPayoffGame`: finite sink-free multidigraph game arena with
  integer edge weights bounded in absolute value by `maxWeight`.
* `Cslib.Algorithms.Games.MeanPayoff.IsValidProgressMeasure`: small energy progress measure
  `g : Fin n → WithTop ℕ` with finite values capped at `(n - 1) * maxWeight`.
* `Cslib.Algorithms.Games.MeanPayoff.leastProgressMeasure`,
  `Cslib.Algorithms.Games.MeanPayoff.liftTrace`,
  `Cslib.Algorithms.Games.MeanPayoff.liftedOutDegreeSum`: computable least small energy progress
  measure, single-vertex lift trace, and combinatorial sum of lifted-vertex out-degrees.
* `Cslib.Algorithms.Games.MeanPayoff.inducedStrategy0`: computable positional Player 0 strategy
  extracted from a progress measure via `List.argmin`.
* `Cslib.Algorithms.Games.MeanPayoff.bellmanFordPotential`: computable `(n - 1)`-round Bellman–Ford
  integer potential.
* `Cslib.Algorithms.Games.MeanPayoff.karpMinCycleMean`: computable 1-player Karp minimum cycle mean
  over `ℚ`.
* `Cslib.Algorithms.Games.MeanPayoff.thresholdGame`: edge-scaled threshold game
  (`w ↦ q * w - p`, `0 < q`).

## Main results

* `Cslib.Algorithms.Games.MeanPayoff.inducedStrategy0_valid`,
  `Cslib.Algorithms.Games.MeanPayoff.IsValidProgressMeasure.reachable_simpleCycle_nonneg`,
  `Cslib.Algorithms.Games.MeanPayoff.IsValidProgressMeasure.player0WinsSafePrefix`: positional
  Player-0 soundness of small energy progress measures for reachable simple cycles and infinite-play
  prefix drops.
* `Cslib.Algorithms.Games.MeanPayoff.leastProgressMeasure_isValid`,
  `Cslib.Algorithms.Games.MeanPayoff.leastProgressMeasure_le`: exact least progress measure in the
  pointwise `WithTop ℕ` order.
* `Cslib.Algorithms.Games.MeanPayoff.leastProgressMeasure_ne_top_iff_exists_progressMeasure`,
  `Cslib.Algorithms.Games.MeanPayoff.leastProgressMeasure_ne_top_iff_player0WinsSimpleCycles`,
  `Cslib.Algorithms.Games.MeanPayoff.leastProgressMeasure_ne_top_iff_player0WinsSafePrefix`:
  positional Player-0 soundness and completeness equivalences for `leastProgressMeasure G u ≠ ⊤`.
* `Cslib.Algorithms.Games.MeanPayoff.mem_liftTrace_iff_leastProgressMeasure_ne_zero`,
  `Cslib.Algorithms.Games.MeanPayoff.liftTrace_eq_nil_iff`: exact membership and emptiness
  characterizations of `liftTrace` via `leastProgressMeasure` and `IsValidProgressMeasure`.
* `Cslib.Algorithms.Games.MeanPayoff.liftTrace_count_le_rank`,
  `Cslib.Algorithms.Games.MeanPayoff.liftTrace_count_le_cap_of_winning`,
  `Cslib.Algorithms.Games.MeanPayoff.liftTrace_length_le`,
  `Cslib.Algorithms.Games.MeanPayoff.liftTrace_length_le_of_all_winning`,
  `Cslib.Algorithms.Games.MeanPayoff.liftedOutDegreeSum_le`,
  `Cslib.Algorithms.Games.MeanPayoff.liftedOutDegreeSum_le_of_all_winning`: per-vertex and global
  combinatorial lift-count and lifted out-degree sum bounds.
* `Cslib.Algorithms.Games.MeanPayoff.karpMinCycleMean_le_cycleMean`,
  `Cslib.Algorithms.Games.MeanPayoff.exists_simpleCycle_cycleMean_eq_karpMinCycleMean`: exactness of
  Karp's 1-player minimum cycle-mean formula on sink-free multidigraphs.
* `Cslib.Algorithms.Games.MeanPayoff.karpMinCycleMean_nonneg_iff_exists_potential`,
  `Cslib.Algorithms.Games.MeanPayoff.karpMinCycleMean_nonneg_iff_bellmanFordPotential`,
  `Cslib.Algorithms.Games.MeanPayoff.bellmanFordPotential_valid_of_nonneg_simpleCycles`: 1-player
  potential duality and computable `(n - 1)`-round Bellman–Ford witness.
* `Cslib.Algorithms.Games.MeanPayoff.player0WinsThreshold_iff_leastProgressMeasure_ne_top`,
  `Cslib.Algorithms.Games.MeanPayoff.threshold_le_karpMinCycleMean_iff_exists_potential`,
  `Cslib.Algorithms.Games.MeanPayoff.threshold_le_karpMinCycleMean_iff_bellmanFordPotential`:
  positional Player-0 and 1-player rational threshold reductions (`0 < q`).

## References

* [Bellman1958]
* [BrimEtAl2011]
* [CLRS2009], Sections 24.1 and 24.4
* [Karp1978]
* [ZwickPaterson1996]
-/

public section

namespace Cslib.Algorithms.Games.MeanPayoff

/-! ### Finite deterministic mean-payoff game arenas, walks, and plays -/

/-- The two players of a deterministic mean-payoff game: `zero` (maximizer / energy maintainer)
and `one` (minimizer / adversary). -/
inductive Player : Type
  | zero
  | one
  deriving DecidableEq, Repr

/-- A directed weighted edge to `target : Fin n` with integer weight `weight : ℤ`. -/
structure Edge (n : ℕ) : Type where
  /-- Destination vertex of the edge. -/
  target : Fin n
  /-- Integer weight of the edge. -/
  weight : ℤ
  deriving DecidableEq, Repr

/-- A finite deterministic two-player mean-payoff game on vertex set `Fin n` where every vertex
has at least one outgoing edge and every edge weight has absolute value at most `maxWeight`. -/
structure MeanPayoffGame (n : ℕ) : Type where
  /-- Partition of vertices between Player 0 and Player 1. -/
  owner : Fin n → Player
  /-- Outgoing edge list for each vertex. -/
  edges : Fin n → List (Edge n)
  /-- Upper bound `W` on `|e.weight|` across all edges. -/
  maxWeight : ℕ
  /-- Every vertex has at least one outgoing edge (no deadlocks). -/
  edges_nonempty : ∀ u : Fin n, edges u ≠ []
  /-- Every edge weight lies in `[-maxWeight, maxWeight]`. -/
  weight_bound : ∀ (u : Fin n) (e : Edge n), e ∈ edges u → e.weight.natAbs ≤ maxWeight

/-- Energy progress measure cap `M = (n - 1) * W`. -/
@[expose] def MeanPayoffGame.cap {n : ℕ} (G : MeanPayoffGame n) : ℕ :=
  (n - 1) * G.maxWeight

/-- Total number of directed edges `|E| = ∑ u, deg⁺(u)` in `G`. -/
@[expose] def MeanPayoffGame.totalEdges {n : ℕ} (G : MeanPayoffGame n) : ℕ :=
  ∑ u : Fin n, (G.edges u).length

/-- A positional strategy `σ` for Player 0 picks a valid outgoing edge at every Player 0 vertex. -/
@[expose] def IsValidStrategy0 {n : ℕ} (G : MeanPayoffGame n) (σ : Fin n → Edge n) : Prop :=
  ∀ u : Fin n, G.owner u = Player.zero → σ u ∈ G.edges u

/-- Edge `e` is allowed from vertex `u` under Player 0's positional strategy `σ`. -/
@[expose] def IsAllowedEdge {n : ℕ} (G : MeanPayoffGame n) (σ : Fin n → Edge n)
    (u : Fin n) (e : Edge n) : Prop :=
  e ∈ G.edges u ∧ (G.owner u = Player.zero → e = σ u)

/-- A finite edge list `p` forms a valid directed walk in `G` starting at `u`. -/
@[expose] def IsWalkFrom {n : ℕ} (G : MeanPayoffGame n) : Fin n → List (Edge n) → Prop
  | _, [] => True
  | u, e :: rest => e ∈ G.edges u ∧ IsWalkFrom G e.target rest

/-- A finite edge list `p` forms a valid walk from `u` consistent with Player 0's strategy `σ`. -/
@[expose] def IsStratWalkFrom {n : ℕ} (G : MeanPayoffGame n) (σ : Fin n → Edge n) :
    Fin n → List (Edge n) → Prop
  | _, [] => True
  | u, e :: rest => IsAllowedEdge G σ u e ∧ IsStratWalkFrom G σ e.target rest

/-- Final vertex reached after following edge walk `p` from `u`. -/
@[expose] def walkEnd {n : ℕ} : Fin n → List (Edge n) → Fin n
  | u, [] => u
  | _, e :: rest => walkEnd e.target rest

/-- Sum of integer weights along edge walk `p`. -/
@[expose] def walkWeight {n : ℕ} : List (Edge n) → ℤ
  | [] => 0
  | e :: rest => e.weight + walkWeight rest

/-- List of source vertices of each edge in walk `p` starting from `u`. -/
@[expose] def walkStarts {n : ℕ} : Fin n → List (Edge n) → List (Fin n)
  | _, [] => []
  | u, e :: rest => u :: walkStarts e.target rest

private def walkVertices {n : ℕ} : Fin n → List (Edge n) → List (Fin n)
  | u, [] => [u]
  | u, e :: rest => u :: walkVertices e.target rest

/-- `c` is a simple directed cycle in `G` starting and ending at `u`. -/
@[expose] def IsSimpleCycle {n : ℕ} (G : MeanPayoffGame n) (u : Fin n)
    (c : List (Edge n)) : Prop :=
  IsWalkFrom G u c ∧ c ≠ [] ∧ walkEnd u c = u ∧ (walkStarts u c).Nodup

/-- `c` is a simple directed cycle starting and ending at `u` consistent with strategy `σ`. -/
@[expose] def IsStratSimpleCycle {n : ℕ} (G : MeanPayoffGame n) (σ : Fin n → Edge n)
    (u : Fin n) (c : List (Edge n)) : Prop :=
  IsStratWalkFrom G σ u c ∧ c ≠ [] ∧ walkEnd u c = u ∧ (walkStarts u c).Nodup

/-- Rational cycle mean `(∑ w) / |c|` of a walk or cycle `c`. -/
@[expose] def cycleMean {n : ℕ} (c : List (Edge n)) : ℚ :=
  (walkWeight c : ℚ) / (c.length : ℚ)

/-- Vertex reached at step `k` of an infinite play `π : ℕ → Edge n` starting at `u`. -/
@[expose] def playVertex {n : ℕ} (u : Fin n) (π : ℕ → Edge n) : ℕ → Fin n
  | 0 => u
  | k + 1 => (π k).target

/-- `π` is a valid infinite play from `u` against Player 0's positional strategy `σ`. -/
@[expose] def IsInfinitePlay {n : ℕ} (G : MeanPayoffGame n) (σ : Fin n → Edge n)
    (u : Fin n) (π : ℕ → Edge n) : Prop :=
  ∀ k : ℕ, IsAllowedEdge G σ (playVertex u π k) (π k)

/-- Partial sum of the first `k` edge weights along an infinite play `π`. -/
@[expose] def playPrefixSum {n : ℕ} (π : ℕ → Edge n) : ℕ → ℤ
  | 0 => 0
  | k + 1 => playPrefixSum π k + (π k).weight

/-- Positional strategy `σ` guarantees every simple cycle reachable from `u` has sum `≥ 0`. -/
@[expose] def Player0WinsSimpleCycles {n : ℕ} (G : MeanPayoffGame n) (σ : Fin n → Edge n)
    (u : Fin n) : Prop :=
  IsValidStrategy0 G σ ∧
    ∀ (p c : List (Edge n)), IsStratWalkFrom G σ u p →
      IsStratSimpleCycle G σ (walkEnd u p) c → 0 ≤ walkWeight c

/-- Positional strategy `σ` guarantees every infinite play from `u` avoids `< -M` prefix drops. -/
@[expose] def Player0WinsSafePrefix {n : ℕ} (G : MeanPayoffGame n) (σ : Fin n → Edge n)
    (u : Fin n) : Prop :=
  IsValidStrategy0 G σ ∧
    ∀ (π : ℕ → Edge n), IsInfinitePlay G σ u π → ∀ k : ℕ, -(G.cap : ℤ) ≤ playPrefixSum π k

/-! ### Capped energy progress measures and computable monotone lifting -/

/-- Predicate asserting that a progress-measure value in `WithTop ℕ` is capped at `M`
(`x ≤ M` or `x = ⊤`). -/
@[expose] def IsCapped (M : ℕ) (x : WithTop ℕ) : Prop :=
  x ≤ (M : WithTop ℕ) ∨ x = ⊤

/-- Ordinal rank of a `WithTop ℕ` progress-measure value in `{0, …, M + 1}`, mapping `⊤` to
`M + 1`. -/
@[expose] def energyRank (M : ℕ) (x : WithTop ℕ) : ℕ :=
  x.untopD (M + 1)

/-- Local energy-consistency inequality `x + w ≥ y` on `WithTop ℕ`. -/
@[expose] def energyValidEdge : WithTop ℕ → ℤ → WithTop ℕ → Prop
  | ⊤, _, _ => True
  | (_ : ℕ), _, ⊤ => False
  | (a : ℕ), w, (b : ℕ) => (b : ℤ) ≤ (a : ℤ) + w

private def edgeReq (M : ℕ) (w : ℤ) : WithTop ℕ → WithTop ℕ
  | ⊤ => ⊤
  | (b : ℕ) =>
    let r := ((b : ℤ) - w).toNat
    if r ≤ M then WithTop.some r else ⊤

/-- Computable positional Player 0 strategy induced by an energy progress measure `g`, selecting
the first outgoing edge minimizing the local energy requirement [BrimEtAl2011, Section 3]. -/
def inducedStrategy0 {n : ℕ} (G : MeanPayoffGame n)
    (g : Fin n → WithTop ℕ) (u : Fin n) : Edge n :=
  ((G.edges u).argmin fun e => edgeReq G.cap e.weight (g e.target)).getD
    ((G.edges u).head (G.edges_nonempty u))

private def liftTarget {n : ℕ} (G : MeanPayoffGame n)
    (g : Fin n → WithTop ℕ) (u : Fin n) : WithTop ℕ :=
  match G.owner u with
  | Player.zero =>
    let best := inducedStrategy0 G g u
    edgeReq G.cap best.weight (g best.target)
  | Player.one =>
    ((G.edges u).map fun e => edgeReq G.cap e.weight (g e.target)).foldl max ((0 : ℕ) : WithTop ℕ)

/-- `g : Fin n → WithTop ℕ` is a valid small energy progress measure capped at `M = (n - 1) * W`
[BrimEtAl2011, Section 3]. -/
@[expose] def IsValidProgressMeasure {n : ℕ} (G : MeanPayoffGame n)
    (g : Fin n → WithTop ℕ) : Prop :=
  (∀ u : Fin n, IsCapped G.cap (g u)) ∧
    ∀ u : Fin n, match G.owner u with
      | Player.zero => ∃ e ∈ G.edges u, energyValidEdge (g u) e.weight (g e.target)
      | Player.one => ∀ e ∈ G.edges u, energyValidEdge (g u) e.weight (g e.target)

private def liftVertex {n : ℕ} (G : MeanPayoffGame n)
    (g : Fin n → WithTop ℕ) (u : Fin n) : Fin n → WithTop ℕ :=
  fun v => if v = u then max (g u) (liftTarget G g u) else g v

private def findInconsistent {n : ℕ} (G : MeanPayoffGame n)
    (g : Fin n → WithTop ℕ) : Option (Fin n) :=
  (List.finRange n).find? fun u => decide (¬ liftTarget G g u ≤ g u)

private structure LiftResult (n : ℕ) : Type where
  measure : Fin n → WithTop ℕ
  trace : List (Fin n)

private def liftLoop {n : ℕ} (G : MeanPayoffGame n) :
    ℕ → (Fin n → WithTop ℕ) → LiftResult n
  | 0, g => ⟨g, []⟩
  | fuel + 1, g =>
    match findInconsistent G g with
    | none => ⟨g, []⟩
    | some u =>
      let res := liftLoop G fuel (liftVertex G g u)
      ⟨res.measure, u :: res.trace⟩

private def runEnergyLifting {n : ℕ} (G : MeanPayoffGame n) : LiftResult n :=
  liftLoop G (n * (G.cap + 1)) (fun _ => ((0 : ℕ) : WithTop ℕ))

/-- Computable least small energy progress measure of `G` [BrimEtAl2011, Section 3]. -/
def leastProgressMeasure {n : ℕ} (G : MeanPayoffGame n) : Fin n → WithTop ℕ :=
  (runEnergyLifting G).measure

/-- Sequence of single-vertex lifts performed while computing `leastProgressMeasure G`. -/
def liftTrace {n : ℕ} (G : MeanPayoffGame n) : List (Fin n) :=
  (runEnergyLifting G).trace

/-- Combinatorial sum of outgoing degrees `∑_{u ∈ liftTrace G} deg⁺(u)` over the lifted-vertex
sequence `liftTrace G`. Note: this counts outgoing edges of lifted vertices only, not machine
running time (each step of the reference loop also rescans `Fin n` to locate an inconsistent
vertex). -/
@[expose] def liftedOutDegreeSum {n : ℕ} (G : MeanPayoffGame n) : ℕ :=
  ((liftTrace G).map fun u => (G.edges u).length).sum

/-! ### 1-player Karp minimum cycle mean, Bellman–Ford potential, and threshold reduction -/

/-- Integer potential `φ : Fin n → ℤ` certifying non-negative cycle weights: `φ u + w ≥ φ v`
[CLRS2009, Section 24.4]. -/
@[expose] def IsValidPotential {n : ℕ} (G : MeanPayoffGame n) (φ : Fin n → ℤ) : Prop :=
  ∀ (u : Fin n) (e : Edge n), e ∈ G.edges u → φ e.target ≤ φ u + e.weight

private def exactWalkStep {n : ℕ} (G : MeanPayoffGame n) (d : Fin n → ℤ) (u : Fin n) : ℤ :=
  let best := ((G.edges u).argmin fun e => e.weight + d e.target).getD
    ((G.edges u).head (G.edges_nonempty u))
  best.weight + d best.target

private def bfStep {n : ℕ} (G : MeanPayoffGame n) (d : Fin n → ℤ) (u : Fin n) : ℤ :=
  min (d u) (exactWalkStep G d u)

private def bfIter {n : ℕ} (G : MeanPayoffGame n) : ℕ → Fin n → ℤ
  | 0 => fun _ => 0
  | k + 1 => bfStep G (bfIter G k)

/-- Computable `(n - 1)`-round Bellman–Ford integer potential witness `u ↦ -bfIter G (n - 1) u`
[Bellman1958] [CLRS2009, Section 24.1]. -/
def bellmanFordPotential {n : ℕ} (G : MeanPayoffGame n) : Fin n → ℤ :=
  fun u => -bfIter G (n - 1) u

private def exactWalkMin {n : ℕ} (G : MeanPayoffGame n) : ℕ → Fin n → ℤ
  | 0 => fun _ => 0
  | k + 1 => exactWalkStep G (exactWalkMin G k)

private def karpVertexRatio {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n) (u : Fin n) : ℚ :=
  let ratio : Fin n → ℚ := fun k =>
    ((exactWalkMin G n u - exactWalkMin G k.val u : ℤ) : ℚ) / ((n - k.val : ℕ) : ℚ)
  ((List.finRange n).map ratio).foldl max (ratio ⟨0, hn⟩)

/-- Computable 1-player Karp minimum cycle mean `min_u max_{k < n} (d_n(u) - d_k(u)) / (n - k)`
on a sink-free multidigraph (using minimum length-`k` walks starting at `u`, the reversed-walk
variant of [Karp1978]). -/
def karpMinCycleMean {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n) : ℚ :=
  let best := ((List.finRange n).argmin (karpVertexRatio G hn)).getD ⟨0, hn⟩
  karpVertexRatio G hn best

private def scaleEdge {n : ℕ} (p : ℤ) (q : ℕ) (e : Edge n) : Edge n :=
  ⟨e.target, (q : ℤ) * e.weight - p⟩

/-- Threshold-shifted game reducing cycle-mean threshold `≥ p / q` (`0 < q`) to `≥ 0` via edge
scaling `w ↦ q * w - p` [ZwickPaterson1996] [BrimEtAl2011]. At zero denominator this map
still produces weights `-p`, but `Player0WinsThreshold` excludes that case. -/
@[expose] def thresholdGame {n : ℕ} (G : MeanPayoffGame n) (p : ℤ) (q : ℕ) :
    MeanPayoffGame n where
  owner := G.owner
  edges := fun u => (G.edges u).map fun e => ⟨e.target, (q : ℤ) * e.weight - p⟩
  maxWeight := q * G.maxWeight + p.natAbs
  edges_nonempty u := by
    simp [G.edges_nonempty u]
  weight_bound u e he := by
    rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    have hbw := G.weight_bound u e₀ he₀
    dsimp only
    have h1 : ((q : ℤ) * e₀.weight - p).natAbs ≤
        ((q : ℤ) * e₀.weight).natAbs + (-p).natAbs := by
      simpa [sub_eq_add_neg] using Int.natAbs_add_le ((q : ℤ) * e₀.weight) (-p)
    have h2 : ((q : ℤ) * e₀.weight).natAbs = q * e₀.weight.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h3 : (-p).natAbs = p.natAbs := Int.natAbs_neg p
    rw [h2, h3] at h1
    exact le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left q hbw) _)

/-- A positive denominator and a positional strategy `σ` guaranteeing that every reachable
simple cycle from `u` has mean `≥ p / q`. -/
@[expose] def Player0WinsThreshold {n : ℕ} (G : MeanPayoffGame n) (p : ℤ) (q : ℕ)
    (σ : Fin n → Edge n) (u : Fin n) : Prop :=
  0 < q ∧ IsValidStrategy0 G σ ∧
    ∀ (pwalk c : List (Edge n)), IsStratWalkFrom G σ u pwalk →
      IsStratSimpleCycle G σ (walkEnd u pwalk) c → (p : ℚ) / (q : ℚ) ≤ cycleMean c

/-! ### Private walk and cycle decomposition lemmas -/

private def IsEdgeWalk {n : ℕ} (P : Fin n → Edge n → Prop) : Fin n → List (Edge n) → Prop
  | _, [] => True
  | u, e :: rest => P u e ∧ IsEdgeWalk P e.target rest

private theorem isWalkFrom_iff_isEdgeWalk {n : ℕ} (G : MeanPayoffGame n)
    (u : Fin n) (p : List (Edge n)) :
    IsWalkFrom G u p ↔ IsEdgeWalk (fun v e => e ∈ G.edges v) u p := by
  induction p generalizing u with
  | nil => rfl
  | cons e rest ih => exact and_congr_right fun _ => ih e.target

private theorem isStratWalkFrom_iff_isEdgeWalk {n : ℕ} (G : MeanPayoffGame n)
    (σ : Fin n → Edge n) (u : Fin n) (p : List (Edge n)) :
    IsStratWalkFrom G σ u p ↔ IsEdgeWalk (IsAllowedEdge G σ) u p := by
  induction p generalizing u with
  | nil => rfl
  | cons e rest ih => exact and_congr_right fun _ => ih e.target

private theorem isEdgeWalk_getElem {n : ℕ} {P : Fin n → Edge n → Prop}
    {w : Fin n} {q : List (Edge n)} (hq : IsEdgeWalk P w q)
    (i : ℕ) (hi : i < q.length) :
    P (walkEnd w (q.take i)) q[i] ∧ q[i].target = walkEnd w (q.take (i + 1)) := by
  induction q generalizing w i with
  | nil => simp at hi
  | cons e rest ih =>
    cases i with
    | zero => exact ⟨hq.1, rfl⟩
    | succ i => exact ih hq.2 i (Nat.lt_of_succ_lt_succ hi)

private theorem walkEnd_append {n : ℕ} (u : Fin n) (p₁ p₂ : List (Edge n)) :
    walkEnd u (p₁ ++ p₂) = walkEnd (walkEnd u p₁) p₂ := by
  induction p₁ generalizing u with
  | nil => rfl
  | cons e rest ih => exact ih e.target

private theorem walkWeight_append {n : ℕ} (p₁ p₂ : List (Edge n)) :
    walkWeight (p₁ ++ p₂) = walkWeight p₁ + walkWeight p₂ := by
  induction p₁ with
  | nil => simp [walkWeight]
  | cons e rest ih => simp [walkWeight, ih, add_assoc]

private theorem isEdgeWalk_append {n : ℕ} {P : Fin n → Edge n → Prop}
    (u : Fin n) (p₁ p₂ : List (Edge n)) :
    IsEdgeWalk P u (p₁ ++ p₂) ↔ IsEdgeWalk P u p₁ ∧ IsEdgeWalk P (walkEnd u p₁) p₂ := by
  induction p₁ generalizing u with
  | nil => simp [IsEdgeWalk, walkEnd]
  | cons e rest ih =>
    simp only [List.cons_append, IsEdgeWalk, walkEnd, ih, and_assoc]

private theorem isEdgeWalk_split_cycle {n : ℕ} {P : Fin n → Edge n → Prop}
    {v : Fin n} {a b d : List (Edge n)} (hw : IsEdgeWalk P v (a ++ b ++ d))
    (hbend : walkEnd (walkEnd v a) b = walkEnd v a) :
    IsEdgeWalk P v a ∧ IsEdgeWalk P (walkEnd v a) b ∧ IsEdgeWalk P (walkEnd v a) d := by
  obtain ⟨hab, hd⟩ := (isEdgeWalk_append v (a ++ b) d).mp hw
  obtain ⟨ha, hb⟩ := (isEdgeWalk_append v a b).mp hab
  rw [walkEnd_append, hbend] at hd
  exact ⟨ha, hb, hd⟩

private theorem walkStarts_length {n : ℕ} (u : Fin n) (p : List (Edge n)) :
    (walkStarts u p).length = p.length := by
  induction p generalizing u with
  | nil => rfl
  | cons e rest ih => simp [walkStarts, ih]

private theorem walkVertices_length {n : ℕ} (u : Fin n) (p : List (Edge n)) :
    (walkVertices u p).length = p.length + 1 := by
  induction p generalizing u with
  | nil => rfl
  | cons e rest ih => simp [walkVertices, ih]

private theorem simple_walk_length_lt {n : ℕ} {u : Fin n} {p : List (Edge n)}
    (hnd : (walkVertices u p).Nodup) : p.length < n := by
  have hcard : (walkVertices u p).length ≤ Fintype.card (Fin n) :=
    List.Nodup.length_le_card hnd
  rw [walkVertices_length, Fintype.card_fin] at hcard
  omega

private theorem split_at_mem_walkStarts {n : ℕ} {u v : Fin n} {p : List (Edge n)}
    (hv : v ∈ walkStarts u p) :
    ∃ (p₁ p₂ : List (Edge n)), p = p₁ ++ p₂ ∧ p₂ ≠ [] ∧ walkEnd u p₁ = v := by
  induction p generalizing u with
  | nil => simp [walkStarts] at hv
  | cons e rest ih =>
    simp only [walkStarts, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact ⟨[], e :: rest, rfl, List.cons_ne_nil _ _, rfl⟩
    · rcases ih hv' with ⟨q₁, q₂, hq, hq2, hend⟩
      exact ⟨e :: q₁, q₂, by simp [hq], hq2, hend⟩

private theorem split_at_mem_walkVertices {n : ℕ} {u v : Fin n} {p : List (Edge n)}
    (hv : v ∈ walkVertices u p) :
    ∃ (p₁ p₂ : List (Edge n)), p = p₁ ++ p₂ ∧ walkEnd u p₁ = v := by
  induction p generalizing u with
  | nil =>
    simp only [walkVertices, List.mem_singleton] at hv
    exact ⟨[], [], rfl, hv.symm⟩
  | cons e rest ih =>
    simp only [walkVertices, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact ⟨[], e :: rest, rfl, rfl⟩
    · rcases ih hv' with ⟨q₁, q₂, hq, hend⟩
      exact ⟨e :: q₁, q₂, by simp [hq], hend⟩

private theorem split_of_not_nodup_starts {n : ℕ} {u : Fin n} {p : List (Edge n)}
    (hnd : ¬ (walkStarts u p).Nodup) :
    ∃ (a b d : List (Edge n)), p = a ++ b ++ d ∧ b ≠ [] ∧ d ≠ [] ∧
      walkEnd (walkEnd u a) b = walkEnd u a := by
  induction p generalizing u with
  | nil => exact absurd List.nodup_nil hnd
  | cons e rest ih =>
    simp only [walkStarts, List.nodup_cons, not_and] at hnd
    by_cases hmem : u ∈ walkStarts e.target rest
    · rcases split_at_mem_walkStarts hmem with ⟨q₁, q₂, hq, hq2, hend⟩
      exact ⟨[], e :: q₁, q₂, by simp [hq], List.cons_ne_nil _ _, hq2, hend⟩
    · rcases ih (hnd hmem) with ⟨a, b, d, hq, hb, hd, hend⟩
      exact ⟨e :: a, b, d, by simp [hq], hb, hd, hend⟩

private theorem split_of_not_nodup_vertices {n : ℕ} {u : Fin n} {p : List (Edge n)}
    (hnd : ¬ (walkVertices u p).Nodup) :
    ∃ (a b d : List (Edge n)), p = a ++ b ++ d ∧ b ≠ [] ∧
      walkEnd (walkEnd u a) b = walkEnd u a := by
  induction p generalizing u with
  | nil => exact absurd (List.nodup_singleton u) hnd
  | cons e rest ih =>
    simp only [walkVertices, List.nodup_cons, not_and] at hnd
    by_cases hmem : u ∈ walkVertices e.target rest
    · rcases split_at_mem_walkVertices hmem with ⟨q₁, q₂, hq, hend⟩
      exact ⟨[], e :: q₁, q₂, by simp [hq], List.cons_ne_nil _ _, hend⟩
    · rcases ih (hnd hmem) with ⟨a, b, d, hq, hb, hend⟩
      exact ⟨e :: a, b, d, by simp [hq], hb, hend⟩

private theorem cycle_weight_rat_ge_of_simple {n : ℕ} {P : Fin n → Edge n → Prop}
    {u : Fin n} {μ : ℚ}
    (hsimple : ∀ (p c : List (Edge n)), IsEdgeWalk P u p → IsEdgeWalk P (walkEnd u p) c →
      c ≠ [] → walkEnd (walkEnd u p) c = walkEnd u p → (walkStarts (walkEnd u p) c).Nodup →
      μ * (c.length : ℚ) ≤ (walkWeight c : ℚ)) :
    ∀ (k : ℕ) (p c : List (Edge n)), c.length = k → IsEdgeWalk P u p →
      IsEdgeWalk P (walkEnd u p) c → c ≠ [] → walkEnd (walkEnd u p) c = walkEnd u p →
      μ * (c.length : ℚ) ≤ (walkWeight c : ℚ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p c hlen hp hc hne hend
    by_cases hnd : (walkStarts (walkEnd u p) c).Nodup
    · exact hsimple p c hp hc hne hend hnd
    · rcases split_of_not_nodup_starts hnd with ⟨a, b, d, rfl, hb, hd, hbend⟩
      obtain ⟨hwa, hwb, hwd⟩ := isEdgeWalk_split_cycle hc hbend
      have hpa : IsEdgeWalk P u (p ++ a) := (isEdgeWalk_append u p a).mpr ⟨hp, hwa⟩
      have hblt : b.length < k := by
        have hdp : 0 < d.length := List.length_pos_of_ne_nil hd
        simp only [List.length_append] at hlen
        omega
      have hadlt : (a ++ d).length < k := by
        have hbp : 0 < b.length := List.length_pos_of_ne_nil hb
        simp only [List.length_append] at hlen ⊢
        omega
      have hb_ge : μ * (b.length : ℚ) ≤ (walkWeight b : ℚ) := by
        have h := ih b.length hblt (p ++ a) b rfl hpa
        rw [walkEnd_append] at h
        exact h hwb hb hbend
      have had_walk : IsEdgeWalk P (walkEnd u p) (a ++ d) :=
        (isEdgeWalk_append _ a d).mpr ⟨hwa, hwd⟩
      have had_end : walkEnd (walkEnd u p) (a ++ d) = walkEnd u p := by
        rw [walkEnd_append]
        have h := hend
        rw [walkEnd_append, walkEnd_append, hbend] at h
        exact h
      have had_ne : a ++ d ≠ [] := fun h => hd (List.append_eq_nil_iff.mp h).2
      have had_ge : μ * ((a ++ d).length : ℚ) ≤ (walkWeight (a ++ d) : ℚ) :=
        ih (a ++ d).length hadlt p (a ++ d) rfl hp had_walk had_ne had_end
      have hlen_eq : ((a ++ b ++ d).length : ℚ) = ((a ++ d).length : ℚ) + (b.length : ℚ) := by
        simp only [List.length_append, Nat.cast_add]
        ring
      have hw_eq : (walkWeight (a ++ b ++ d) : ℚ) =
          (walkWeight (a ++ d) : ℚ) + (walkWeight b : ℚ) := by
        simp only [walkWeight_append, Int.cast_add]
        ring
      rw [hlen_eq, hw_eq, mul_add]
      linarith

private theorem exists_simple_walk_rat_le {n : ℕ} {P : Fin n → Edge n → Prop}
    {u : Fin n} {μ : ℚ}
    (hsimple : ∀ (p c : List (Edge n)), IsEdgeWalk P u p → IsEdgeWalk P (walkEnd u p) c →
      c ≠ [] → walkEnd (walkEnd u p) c = walkEnd u p → (walkStarts (walkEnd u p) c).Nodup →
      μ * (c.length : ℚ) ≤ (walkWeight c : ℚ)) :
    ∀ (k : ℕ) (p : List (Edge n)), p.length = k → IsEdgeWalk P u p →
      ∃ q : List (Edge n), IsEdgeWalk P u q ∧ (walkVertices u q).Nodup ∧
        walkEnd u q = walkEnd u p ∧ q.length ≤ p.length ∧
        (walkWeight q : ℚ) + μ * ((p.length - q.length : ℕ) : ℚ) ≤ (walkWeight p : ℚ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p hlen hp
    by_cases hnd : (walkVertices u p).Nodup
    · refine ⟨p, hp, hnd, rfl, le_rfl, ?_⟩
      simp
    · rcases split_of_not_nodup_vertices hnd with ⟨a, b, d, rfl, hb, hbend⟩
      obtain ⟨hwa, hwb, hwd⟩ := isEdgeWalk_split_cycle hp hbend
      have had_walk : IsEdgeWalk P u (a ++ d) := (isEdgeWalk_append u a d).mpr ⟨hwa, hwd⟩
      have had_end : walkEnd u (a ++ d) = walkEnd u (a ++ b ++ d) := by
        rw [walkEnd_append, walkEnd_append, walkEnd_append, hbend]
      have hbp : 0 < b.length := List.length_pos_of_ne_nil hb
      have had_lt : (a ++ d).length < k := by
        simp only [List.length_append] at hlen ⊢
        omega
      have hb_ge : μ * (b.length : ℚ) ≤ (walkWeight b : ℚ) :=
        cycle_weight_rat_ge_of_simple hsimple b.length a b rfl hwa hwb hb hbend
      rcases ih (a ++ d).length had_lt (a ++ d) rfl had_walk with
        ⟨q, hq, hqnd, hqend, hqlen, hqw⟩
      have hqlen' : q.length ≤ (a ++ b ++ d).length := by
        simp only [List.length_append] at hqlen ⊢
        omega
      refine ⟨q, hq, hqnd, hqend.trans had_end, hqlen', ?_⟩
      have hsub : (((a ++ b ++ d).length - q.length : ℕ) : ℚ) =
          (((a ++ d).length - q.length : ℕ) : ℚ) + (b.length : ℚ) := by
        have hnat : (a ++ b ++ d).length - q.length = ((a ++ d).length - q.length) + b.length := by
          simp only [List.length_append] at hqlen ⊢
          omega
        rw [hnat, Nat.cast_add]
      have hw_eq : (walkWeight (a ++ b ++ d) : ℚ) =
          (walkWeight (a ++ d) : ℚ) + (walkWeight b : ℚ) := by
        simp only [walkWeight_append, Int.cast_add]
        ring
      rw [hsub, hw_eq, mul_add]
      linarith

/-! ### Private energy-order algebra and soundness helpers -/

private theorem zero_le_withTop (x : WithTop ℕ) : ((0 : ℕ) : WithTop ℕ) ≤ x := by
  cases x with
  | top => exact le_top
  | coe a => exact WithTop.coe_le_coe.mpr (Nat.zero_le a)

private theorem le_of_isCapped_coe {M a : ℕ} (h : IsCapped M (WithTop.some a)) : a ≤ M :=
  WithTop.coe_le_coe.mp (h.resolve_right WithTop.coe_ne_top)

private theorem isCapped_zero (M : ℕ) : IsCapped M ((0 : ℕ) : WithTop ℕ) :=
  Or.inl (WithTop.coe_le_coe.mpr (Nat.zero_le M))

private theorem isCapped_max {M : ℕ} {x y : WithTop ℕ}
    (hx : IsCapped M x) (hy : IsCapped M y) : IsCapped M (max x y) := by
  rcases hx with hx | rfl
  · rcases hy with hy | rfl
    · exact Or.inl (max_le hx hy)
    · exact Or.inr (max_eq_right le_top)
  · exact Or.inr (max_eq_left le_top)

private theorem edgeReq_isCapped (M : ℕ) (w : ℤ) (val : WithTop ℕ) :
    IsCapped M (edgeReq M w val) := by
  cases val with
  | top => exact Or.inr rfl
  | coe b =>
    dsimp only [edgeReq]
    split_ifs with h
    · exact Or.inl (WithTop.coe_le_coe.mpr h)
    · exact Or.inr rfl

private theorem edgeReq_le_iff {M : ℕ} {w : ℤ} {val x : WithTop ℕ} (hx : IsCapped M x) :
    edgeReq M w val ≤ x ↔ energyValidEdge x w val := by
  cases x with
  | top => exact iff_of_true le_top trivial
  | coe a =>
    have ha : a ≤ M := le_of_isCapped_coe hx
    cases val with
    | top =>
      dsimp only [edgeReq, energyValidEdge]
      simp only [top_le_iff, WithTop.coe_ne_top]
    | coe b =>
      dsimp only [edgeReq, energyValidEdge]
      by_cases h : ((b : ℤ) - w).toNat ≤ M
      · simp only [h, ↓reduceIte, WithTop.coe_le_coe]
        omega
      · simp only [h, ↓reduceIte, top_le_iff, WithTop.coe_ne_top, false_iff]
        omega

private theorem edgeReq_mono {M : ℕ} {w : ℤ} {v₁ v₂ : WithTop ℕ} (h : v₁ ≤ v₂) :
    edgeReq M w v₁ ≤ edgeReq M w v₂ := by
  cases v₁ with
  | top =>
    have hv₂ : v₂ = ⊤ := top_le_iff.mp h
    subst hv₂
    exact le_rfl
  | coe a =>
    cases v₂ with
    | top => exact le_top
    | coe b =>
      have hab : a ≤ b := WithTop.coe_le_coe.mp h
      dsimp only [edgeReq]
      by_cases h1 : ((a : ℤ) - w).toNat ≤ M <;> by_cases h2 : ((b : ℤ) - w).toNat ≤ M <;>
        simp only [h1, h2, ↓reduceIte]
      · exact WithTop.coe_le_coe.mpr (by omega)
      · exact le_top
      · omega
      · exact le_rfl

private theorem energyRank_le_of_capped {M : ℕ} {x : WithTop ℕ} (hx : IsCapped M x) :
    energyRank M x ≤ M + 1 := by
  cases x with
  | top => exact le_rfl
  | coe a =>
    have ha : a ≤ M := le_of_isCapped_coe hx
    simp only [energyRank, WithTop.untopD_coe]
    omega

private theorem energyRank_lt_max_of_not_le {M : ℕ} {x y : WithTop ℕ}
    (hx : IsCapped M x) (hnot : ¬ y ≤ x) :
    energyRank M x < energyRank M (max x y) := by
  cases x with
  | top => exact absurd le_top hnot
  | coe a =>
    have ha : a ≤ M := le_of_isCapped_coe hx
    cases y with
    | top =>
      rw [max_eq_right le_top]
      simp only [energyRank, WithTop.untopD_coe, WithTop.untopD_top]
      omega
    | coe b =>
      have hba : ¬ b ≤ a := fun h => hnot (WithTop.coe_le_coe.mpr h)
      rw [← WithTop.coe_max]
      simp only [energyRank, WithTop.untopD_coe]
      omega

private theorem inducedStrategy0_validEdge {n : ℕ} {G : MeanPayoffGame n}
    {g : Fin n → WithTop ℕ} (hg : IsValidProgressMeasure G g) (u : Fin n) (e : Edge n)
    (he : IsAllowedEdge G (inducedStrategy0 G g) u e) :
    energyValidEdge (g u) e.weight (g e.target) := by
  have hcond := hg.2 u
  cases hown : G.owner u with
  | one =>
    rw [hown] at hcond
    exact hcond e he.1
  | zero =>
    rw [hown] at hcond
    rcases hcond with ⟨e₀, he₀, hve₀⟩
    rw [he.2 hown]
    rw [← edgeReq_le_iff (hg.1 u)] at hve₀ ⊢
    exact (List.getD_argmin_le
      (f := fun e' => edgeReq G.cap e'.weight (g e'.target)) he₀ _).trans hve₀

private theorem energy_step_of_validEdge {a : ℕ} {w : ℤ} {val : WithTop ℕ}
    (hve : energyValidEdge (WithTop.some a) w val) :
    ∃ c : ℕ, val = WithTop.some c ∧ (c : ℤ) ≤ (a : ℤ) + w := by
  cases val with
  | top => exact False.elim hve
  | coe c => exact ⟨c, rfl, hve⟩

private theorem walk_energy_step {n : ℕ} {G : MeanPayoffGame n}
    {g : Fin n → WithTop ℕ} (hg : IsValidProgressMeasure G g)
    {u : Fin n} {p : List (Edge n)} (hp : IsStratWalkFrom G (inducedStrategy0 G g) u p)
    {a : ℕ} (hu : g u = WithTop.some a) :
    ∃ b : ℕ, g (walkEnd u p) = WithTop.some b ∧ (b : ℤ) ≤ (a : ℤ) + walkWeight p := by
  induction p generalizing u a with
  | nil => exact ⟨a, hu, by simp [walkWeight]⟩
  | cons e rest ih =>
    have hve := inducedStrategy0_validEdge hg u e hp.1
    rw [hu] at hve
    obtain ⟨c, hgt, hce⟩ := energy_step_of_validEdge hve
    obtain ⟨b, hgb, hle⟩ := ih hp.2 hgt
    refine ⟨b, hgb, ?_⟩
    dsimp only [walkWeight]
    linarith

/-! ### Positional Player-0 soundness of small energy progress measures -/

/-- The positional Player 0 strategy induced by any `g : Fin n → WithTop ℕ` picks a valid outgoing
edge at every Player 0 vertex. -/
theorem inducedStrategy0_valid {n : ℕ} (G : MeanPayoffGame n) (g : Fin n → WithTop ℕ) :
    IsValidStrategy0 G (inducedStrategy0 G g) :=
  fun u _ => List.getD_argmin_mem (G.edges_nonempty u) _

private theorem playPrefixSum_ge_neg {n : ℕ} {G : MeanPayoffGame n}
    {g : Fin n → WithTop ℕ} {u : Fin n} (hg : IsValidProgressMeasure G g)
    {a : ℕ} (hgu : g u = WithTop.some a)
    {π : ℕ → Edge n} (hπ : IsInfinitePlay G (inducedStrategy0 G g) u π) (k : ℕ) :
    -(a : ℤ) ≤ playPrefixSum π k := by
  have hinv : ∀ m : ℕ, ∃ b : ℕ,
      g (playVertex u π m) = WithTop.some b ∧ (b : ℤ) ≤ (a : ℤ) + playPrefixSum π m := by
    intro m
    induction m with
    | zero => exact ⟨a, hgu, by simp [playPrefixSum]⟩
    | succ m ih =>
      obtain ⟨b, hgb, hle⟩ := ih
      have hve := inducedStrategy0_validEdge hg (playVertex u π m) (π m) (hπ m)
      rw [hgb] at hve
      obtain ⟨c, hgt, hce⟩ := energy_step_of_validEdge hve
      refine ⟨c, hgt, ?_⟩
      dsimp only [playPrefixSum]
      linarith
  obtain ⟨b, _, hle⟩ := hinv k
  omega

/-- Positional soundness (simple cycles): a valid small energy progress measure finite at `u`
(`g u ≠ ⊤`) ensures every reachable simple cycle under `inducedStrategy0 G g` has non-negative
weight [BrimEtAl2011, Section 3]. -/
theorem IsValidProgressMeasure.reachable_simpleCycle_nonneg {n : ℕ} {G : MeanPayoffGame n}
    {g : Fin n → WithTop ℕ} {u : Fin n} (hg : IsValidProgressMeasure G g) (hu : g u ≠ ⊤) :
    Player0WinsSimpleCycles G (inducedStrategy0 G g) u := by
  refine ⟨inducedStrategy0_valid G g, fun p c hp hc => ?_⟩
  obtain ⟨hc_walk, _, hc_end, _⟩ := hc
  cases hgu : g u with
  | top => exact absurd hgu hu
  | coe a =>
    obtain ⟨b, hgb, _⟩ := walk_energy_step hg hp hgu
    obtain ⟨b', hgb', hle⟩ := walk_energy_step hg hc_walk hgb
    rw [hc_end, hgb] at hgb'
    have hbb' : b = b' := WithTop.coe_inj.mp hgb'
    omega

/-- Positional soundness (prefix drops): a valid small energy progress measure finite at `u`
(`g u ≠ ⊤`) ensures every infinite play under `inducedStrategy0 G g` avoids prefix drops below
`-G.cap` [BrimEtAl2011, Section 3]. -/
theorem IsValidProgressMeasure.player0WinsSafePrefix {n : ℕ} {G : MeanPayoffGame n}
    {g : Fin n → WithTop ℕ} {u : Fin n} (hg : IsValidProgressMeasure G g) (hu : g u ≠ ⊤) :
    Player0WinsSafePrefix G (inducedStrategy0 G g) u := by
  refine ⟨inducedStrategy0_valid G g, fun π hπ k => ?_⟩
  cases hgu : g u with
  | top => exact absurd hgu hu
  | coe a =>
    have ha_cap : a ≤ G.cap := le_of_isCapped_coe (hgu ▸ hg.1 u)
    have hge := playPrefixSum_ge_neg hg hgu hπ k
    omega

/-! ### Monotone lifting invariants and least fixed point -/

private theorem liftTarget_isCapped {n : ℕ} (G : MeanPayoffGame n)
    (g : Fin n → WithTop ℕ) (u : Fin n) : IsCapped G.cap (liftTarget G g u) := by
  unfold liftTarget
  cases G.owner u with
  | zero => exact edgeReq_isCapped _ _ _
  | one =>
    let L := (G.edges u).map fun e => edgeReq G.cap e.weight (g e.target)
    by_cases htop : ⊤ ∈ L
    · exact Or.inr (top_le_iff.mp (List.mem_le_foldl_max htop))
    · refine Or.inl (List.foldl_max_le (WithTop.coe_le_coe.mpr (Nat.zero_le G.cap)) fun y hy => ?_)
      rcases List.mem_map.mp hy with ⟨e, _, rfl⟩
      exact (edgeReq_isCapped G.cap e.weight (g e.target)).resolve_right fun h => htop (h ▸ hy)

private theorem liftTarget_le_iff {n : ℕ} (G : MeanPayoffGame n) (g : Fin n → WithTop ℕ)
    (u : Fin n) {x : WithTop ℕ} (hx : IsCapped G.cap x) :
    liftTarget G g u ≤ x ↔
      match G.owner u with
      | Player.zero => ∃ e ∈ G.edges u, energyValidEdge x e.weight (g e.target)
      | Player.one => ∀ e ∈ G.edges u, energyValidEdge x e.weight (g e.target) := by
  unfold liftTarget
  cases G.owner u with
  | zero =>
    constructor
    · intro hle
      exact ⟨inducedStrategy0 G g u, List.getD_argmin_mem (G.edges_nonempty u) _,
        (edgeReq_le_iff hx).mp hle⟩
    · rintro ⟨e, he, hve⟩
      exact (List.getD_argmin_le
        (f := fun e' => edgeReq G.cap e'.weight (g e'.target)) he _).trans
        ((edgeReq_le_iff hx).mpr hve)
  | one =>
    constructor
    · intro hle e he
      exact (edgeReq_le_iff hx).mp
        ((List.mem_le_foldl_max (List.mem_map_of_mem he)).trans hle)
    · intro h
      refine List.foldl_max_le (zero_le_withTop x) fun y hy => ?_
      rcases List.mem_map.mp hy with ⟨e, he, rfl⟩
      exact (edgeReq_le_iff hx).mpr (h e he)

private theorem liftTarget_mono {n : ℕ} (G : MeanPayoffGame n) {g₁ g₂ : Fin n → WithTop ℕ}
    (hle : ∀ v, g₁ v ≤ g₂ v) (u : Fin n) :
    liftTarget G g₁ u ≤ liftTarget G g₂ u := by
  unfold liftTarget
  cases G.owner u with
  | zero =>
    let best₂ := inducedStrategy0 G g₂ u
    have hmem₂ : best₂ ∈ G.edges u := List.getD_argmin_mem (G.edges_nonempty u) _
    exact (List.getD_argmin_le
      (f := fun e' => edgeReq G.cap e'.weight (g₁ e'.target)) hmem₂ _).trans
      (edgeReq_mono (hle best₂.target))
  | one =>
    have h0 : ((0 : ℕ) : WithTop ℕ) ≤
        ((G.edges u).map fun e => edgeReq G.cap e.weight (g₂ e.target)).foldl max
          ((0 : ℕ) : WithTop ℕ) :=
      List.le_foldl_max_self _ _
    refine List.foldl_max_le h0 fun y hy => ?_
    rcases List.mem_map.mp hy with ⟨e, he, rfl⟩
    exact (edgeReq_mono (hle e.target)).trans (List.mem_le_foldl_max (List.mem_map_of_mem he))

private theorem liftVertex_isCapped {n : ℕ} (G : MeanPayoffGame n) {g : Fin n → WithTop ℕ}
    (hg : ∀ v, IsCapped G.cap (g v)) (u v : Fin n) : IsCapped G.cap (liftVertex G g u v) := by
  dsimp only [liftVertex]
  split_ifs
  · exact isCapped_max (hg u) (liftTarget_isCapped G g u)
  · exact hg v

private theorem liftVertex_le_of_valid {n : ℕ} {G : MeanPayoffGame n}
    {g h : Fin n → WithTop ℕ} (hgh : ∀ v, g v ≤ h v)
    (hh : IsValidProgressMeasure G h) (u v : Fin n) :
    liftVertex G g u v ≤ h v := by
  dsimp only [liftVertex]
  split_ifs with hvu
  · subst hvu
    exact max_le (hgh v) ((liftTarget_mono G hgh v).trans
      ((liftTarget_le_iff G h v (hh.1 v)).mpr (hh.2 v)))
  · exact hgh v

private theorem liftLoop_zero_valid {n : ℕ} (G : MeanPayoffGame n) {g : Fin n → WithTop ℕ}
    (hg : ∀ v, IsCapped G.cap (g v))
    (hsum : n * (G.cap + 1) ≤ ∑ v : Fin n, energyRank G.cap (g v)) :
    IsValidProgressMeasure G g := by
  refine ⟨hg, fun u => (liftTarget_le_iff G g u (hg u)).mp ?_⟩
  have hcard : ∑ _v : Fin n, (G.cap + 1) = n * (G.cap + 1) := by simp
  have hu_max : energyRank G.cap (g u) = G.cap + 1 := by
    by_contra hne
    have hlt : energyRank G.cap (g u) < G.cap + 1 :=
      lt_of_le_of_ne (energyRank_le_of_capped (hg u)) hne
    have hsum_lt : ∑ v : Fin n, energyRank G.cap (g v) < ∑ _v : Fin n, (G.cap + 1) :=
      Finset.sum_lt_sum (fun v _ => energyRank_le_of_capped (hg v)) ⟨u, Finset.mem_univ u, hlt⟩
    omega
  cases hgu : g u with
  | top => exact le_top
  | coe a =>
    have ha : a ≤ G.cap := le_of_isCapped_coe (hgu ▸ hg u)
    simp only [hgu, energyRank, WithTop.untopD_coe] at hu_max
    omega

private theorem sum_energyRank_lt_liftVertex {n : ℕ} (G : MeanPayoffGame n)
    {g : Fin n → WithTop ℕ} {u : Fin n} (hgu : IsCapped G.cap (g u))
    (hnot : ¬ liftTarget G g u ≤ g u) :
    ∑ v : Fin n, energyRank G.cap (g v) <
      ∑ v : Fin n, energyRank G.cap (liftVertex G g u v) := by
  have hlt := energyRank_lt_max_of_not_le hgu hnot
  refine Finset.sum_lt_sum (fun v _ => ?_) ⟨u, Finset.mem_univ u, ?_⟩
  · dsimp only [liftVertex]
    split_ifs with hvu
    · subst hvu
      exact le_of_lt hlt
    · exact le_rfl
  · simp only [liftVertex, ↓reduceIte]
    exact hlt

private theorem liftLoop_invariants {n : ℕ} (G : MeanPayoffGame n) :
    ∀ (fuel : ℕ) (g : Fin n → WithTop ℕ), (∀ v, IsCapped G.cap (g v)) →
      (∀ v, IsCapped G.cap ((liftLoop G fuel g).measure v)) ∧
      (∀ h, IsValidProgressMeasure G h → (∀ v, g v ≤ h v) →
        ∀ v, (liftLoop G fuel g).measure v ≤ h v) ∧
      (∀ v, (liftLoop G fuel g).trace.count v + energyRank G.cap (g v) ≤
        energyRank G.cap ((liftLoop G fuel g).measure v)) ∧
      (n * (G.cap + 1) ≤ fuel + ∑ v : Fin n, energyRank G.cap (g v) →
        IsValidProgressMeasure G (liftLoop G fuel g).measure) ∧
      (∀ v, (liftLoop G fuel g).measure v ≠ g v → v ∈ (liftLoop G fuel g).trace) := by
  intro fuel
  induction fuel with
  | zero =>
    intro g hg
    refine ⟨hg, fun _ _ hgh => hgh, fun v => by simp [liftLoop],
      fun hfuel => liftLoop_zero_valid G hg (by simpa [liftLoop] using hfuel),
      fun _ hne => absurd rfl hne⟩
  | succ fuel ih =>
    intro g hg
    dsimp only [liftLoop]
    cases hfind : findInconsistent G g with
    | none =>
      have hvalid : IsValidProgressMeasure G g := by
        refine ⟨hg, fun u => (liftTarget_le_iff G g u (hg u)).mp ?_⟩
        have hnone := List.find?_eq_none.mp hfind u (List.mem_finRange u)
        simpa using hnone
      exact ⟨hg, fun _ _ hgh => hgh, fun v => by simp, fun _ => hvalid,
        fun _ hne => absurd rfl hne⟩
    | some u =>
      have hnot : ¬ liftTarget G g u ≤ g u := by
        have hsome := List.find?_some hfind
        simpa using hsome
      rcases ih (liftVertex G g u) (liftVertex_isCapped G hg u) with
        ⟨hcap', hle', hcnt', hval', hmem'⟩
      refine ⟨hcap', fun h hh hgh => hle' h hh (liftVertex_le_of_valid hgh hh u), ?_, ?_, ?_⟩
      · intro v
        have hcv := hcnt' v
        by_cases hvu : v = u
        · subst hvu
          have hlt := energyRank_lt_max_of_not_le (hg v) hnot
          have hstep : liftVertex G g v v = max (g v) (liftTarget G g v) := by
            simp [liftVertex]
          rw [hstep] at hcv
          simp only [List.count_cons_self]
          omega
        · have hstep : liftVertex G g u v = g v := by simp [liftVertex, hvu]
          rw [hstep] at hcv
          rw [List.count_cons_of_ne (Ne.symm hvu)]
          exact hcv
      · intro hfuel
        have hsum_lt := sum_energyRank_lt_liftVertex G (hg u) hnot
        exact hval' (by omega)
      · intro v hne
        by_cases hvu : v = u
        · exact List.mem_cons.mpr (Or.inl hvu)
        · have hstep : liftVertex G g u v = g v := by simp [liftVertex, hvu]
          refine List.mem_cons_of_mem u (hmem' v ?_)
          rwa [hstep]

/-- Monotone energy lifting always reaches a valid small energy progress measure
[BrimEtAl2011, Section 3]. -/
theorem leastProgressMeasure_isValid {n : ℕ} (G : MeanPayoffGame n) :
    IsValidProgressMeasure G (leastProgressMeasure G) := by
  have h0 : ∀ v : Fin n, IsCapped G.cap ((0 : ℕ) : WithTop ℕ) := fun _ => isCapped_zero G.cap
  rcases liftLoop_invariants G (n * (G.cap + 1)) (fun _ => ((0 : ℕ) : WithTop ℕ)) h0 with
    ⟨_, _, _, hinv, _⟩
  exact hinv (by simp [energyRank])

/-- `leastProgressMeasure G` is pointwise below every valid small energy progress measure
[BrimEtAl2011, Section 3]. -/
theorem leastProgressMeasure_le {n : ℕ} {G : MeanPayoffGame n} {g : Fin n → WithTop ℕ}
    (hg : IsValidProgressMeasure G g) (u : Fin n) :
    leastProgressMeasure G u ≤ g u := by
  have h0 : ∀ v : Fin n, IsCapped G.cap ((0 : ℕ) : WithTop ℕ) := fun _ => isCapped_zero G.cap
  rcases liftLoop_invariants G (n * (G.cap + 1)) (fun _ => ((0 : ℕ) : WithTop ℕ)) h0 with
    ⟨_, hle, _, _, _⟩
  exact hle g hg (fun v => zero_le_withTop (g v)) u

/-- `leastProgressMeasure G u ≠ ⊤` iff some valid small energy progress measure is finite at `u`. -/
theorem leastProgressMeasure_ne_top_iff_exists_progressMeasure {n : ℕ} (G : MeanPayoffGame n)
    (u : Fin n) :
    leastProgressMeasure G u ≠ ⊤ ↔
      ∃ g : Fin n → WithTop ℕ, IsValidProgressMeasure G g ∧ g u ≠ ⊤ := by
  constructor
  · intro h
    exact ⟨leastProgressMeasure G, leastProgressMeasure_isValid G, h⟩
  · rintro ⟨g, hg, hgu⟩ htop
    exact hgu (top_le_iff.mp (htop ▸ leastProgressMeasure_le hg u))

/-! ### Bellman–Ford walk bounds, positional completeness, and combinatorial lift bounds -/

private theorem bfIter_le_walk {n : ℕ} (G : MeanPayoffGame n) :
    ∀ (k : ℕ) (u : Fin n) (p : List (Edge n)),
      IsWalkFrom G u p → p.length ≤ k → bfIter G k u ≤ walkWeight p := by
  intro k
  induction k with
  | zero =>
    intro u p _ hlen
    cases p with
    | nil => exact le_rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro u p hp hlen
    cases p with
    | nil =>
      exact le_trans (min_le_left _ _) (ih u [] trivial (Nat.zero_le k))
    | cons e rest =>
      have h1 : bfIter G (k + 1) u ≤ e.weight + bfIter G k e.target :=
        (min_le_right _ _).trans (List.getD_argmin_le
          (f := fun e' => e'.weight + bfIter G k e'.target) hp.1 _)
      have h2 := ih e.target rest hp.2 (Nat.le_of_succ_le_succ hlen)
      dsimp only [walkWeight]
      linarith

private theorem exists_edge_exactWalkStep {n : ℕ} (G : MeanPayoffGame n)
    (d : Fin n → ℤ) (u : Fin n) :
    ∃ e ∈ G.edges u, exactWalkStep G d u = e.weight + d e.target :=
  ⟨_, List.getD_argmin_mem (G.edges_nonempty u) _, rfl⟩

private theorem exists_walk_eq_bfIter {n : ℕ} (G : MeanPayoffGame n) :
    ∀ (k : ℕ) (u : Fin n),
      ∃ p : List (Edge n), IsWalkFrom G u p ∧ p.length ≤ k ∧ walkWeight p = bfIter G k u := by
  intro k
  induction k with
  | zero =>
    intro u
    exact ⟨[], trivial, le_rfl, rfl⟩
  | succ k ih =>
    intro u
    rcases min_choice (bfIter G k u) (exactWalkStep G (bfIter G k) u) with h | h
    · rcases ih u with ⟨p, hp, hlen, hw⟩
      exact ⟨p, hp, Nat.le_succ_of_le hlen, hw.trans h.symm⟩
    · rcases exists_edge_exactWalkStep G (bfIter G k) u with ⟨e, he, hfe⟩
      rcases ih e.target with ⟨p, hp, hlen, hw⟩
      refine ⟨e :: p, ⟨he, hp⟩, Nat.succ_le_succ hlen, ?_⟩
      dsimp only [walkWeight]
      rw [hw, ← hfe]
      exact h.symm

private theorem walkWeight_ge_neg_mul_maxWeight {n : ℕ} (G : MeanPayoffGame n)
    {u : Fin n} {p : List (Edge n)} (hp : IsWalkFrom G u p) :
    -((p.length : ℤ) * (G.maxWeight : ℤ)) ≤ walkWeight p := by
  induction p generalizing u with
  | nil => simp [walkWeight]
  | cons e rest ih =>
    have hw : e.weight.natAbs ≤ G.maxWeight := G.weight_bound u e hp.1
    have hge : -(G.maxWeight : ℤ) ≤ e.weight := by omega
    have hrest := ih hp.2
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, walkWeight]
    linarith

private theorem bfIter_ge_neg_cap {n : ℕ} (G : MeanPayoffGame n) (v : Fin n) :
    -(G.cap : ℤ) ≤ bfIter G (n - 1) v := by
  obtain ⟨p, hp, hlen, hw⟩ := exists_walk_eq_bfIter G (n - 1) v
  have hge : -((p.length : ℤ) * (G.maxWeight : ℤ)) ≤ walkWeight p :=
    walkWeight_ge_neg_mul_maxWeight G hp
  have hmul : (p.length : ℤ) * (G.maxWeight : ℤ) ≤ ((n - 1 : ℕ) : ℤ) * (G.maxWeight : ℤ) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) (Nat.cast_nonneg _)
  have hcap : (G.cap : ℤ) = ((n - 1 : ℕ) : ℤ) * (G.maxWeight : ℤ) := by
    simp [MeanPayoffGame.cap]
  rw [← hw]
  linarith

private def stratGame {n : ℕ} (G : MeanPayoffGame n) (σ : Fin n → Edge n)
    (hσ : IsValidStrategy0 G σ) : MeanPayoffGame n where
  owner _ := Player.one
  edges u := if G.owner u = Player.zero then [σ u] else G.edges u
  maxWeight := G.maxWeight
  edges_nonempty u := by
    split_ifs
    · exact List.cons_ne_nil _ _
    · exact G.edges_nonempty u
  weight_bound u e he := by
    split_ifs at he with hown
    · simp only [List.mem_singleton] at he
      subst he
      exact G.weight_bound u (σ u) (hσ u hown)
    · exact G.weight_bound u e he

private theorem mem_stratGame_edges_iff {n : ℕ} {G : MeanPayoffGame n} {σ : Fin n → Edge n}
    (hσ : IsValidStrategy0 G σ) (u : Fin n) (e : Edge n) :
    e ∈ (stratGame G σ hσ).edges u ↔ IsAllowedEdge G σ u e := by
  dsimp [stratGame, IsAllowedEdge]
  split_ifs with hown
  · simp only [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨hσ u hown, fun _ => rfl⟩
    · intro h
      exact h.2 hown
  · exact ⟨fun h => ⟨h, fun h0 => absurd h0 hown⟩, fun h => h.1⟩

private theorem isWalkFrom_stratGame_iff {n : ℕ} {G : MeanPayoffGame n} {σ : Fin n → Edge n}
    (hσ : IsValidStrategy0 G σ) (u : Fin n) (p : List (Edge n)) :
    IsWalkFrom (stratGame G σ hσ) u p ↔ IsStratWalkFrom G σ u p := by
  induction p generalizing u with
  | nil => rfl
  | cons e rest ih =>
    exact and_congr (mem_stratGame_edges_iff hσ u e) (ih e.target)

private theorem bfIter_stratGame_edge {n : ℕ} {G : MeanPayoffGame n} {σ : Fin n → Edge n}
    (hσ : IsValidStrategy0 G σ) {v : Fin n} {e : Edge n}
    (hRv : ∀ (p c : List (Edge n)), IsStratWalkFrom G σ v p →
      IsStratSimpleCycle G σ (walkEnd v p) c → 0 ≤ walkWeight c)
    (he : IsAllowedEdge G σ v e) :
    bfIter (stratGame G σ hσ) (n - 1) v ≤
      e.weight + bfIter (stratGame G σ hσ) (n - 1) e.target := by
  let H := stratGame G σ hσ
  obtain ⟨p, hp, _, hwp⟩ := exists_walk_eq_bfIter H (n - 1) e.target
  have hep : IsEdgeWalk (IsAllowedEdge G σ) v (e :: p) := by
    refine ⟨he, (isStratWalkFrom_iff_isEdgeWalk G σ e.target p).mp ?_⟩
    exact (isWalkFrom_stratGame_iff hσ e.target p).mp hp
  have hsimp : ∀ (p₁ c : List (Edge n)), IsEdgeWalk (IsAllowedEdge G σ) v p₁ →
      IsEdgeWalk (IsAllowedEdge G σ) (walkEnd v p₁) c → c ≠ [] →
      walkEnd (walkEnd v p₁) c = walkEnd v p₁ → (walkStarts (walkEnd v p₁) c).Nodup →
      (0 : ℚ) * (c.length : ℚ) ≤ (walkWeight c : ℚ) := by
    intro p₁ c hp₁ hc hne hend hnd
    have hw0 : 0 ≤ walkWeight c :=
      hRv p₁ c ((isStratWalkFrom_iff_isEdgeWalk G σ v p₁).mpr hp₁)
        ⟨(isStratWalkFrom_iff_isEdgeWalk G σ _ c).mpr hc, hne, hend, hnd⟩
    simp only [zero_mul]
    exact_mod_cast hw0
  obtain ⟨q, hq, hqnd, _, _, hqw⟩ :=
    exists_simple_walk_rat_le hsimp (e :: p).length (e :: p) rfl hep
  have hq_walk : IsWalkFrom H v q :=
    (isWalkFrom_stratGame_iff hσ v q).mpr
      ((isStratWalkFrom_iff_isEdgeWalk G σ v q).mpr hq)
  have hq_len : q.length ≤ n - 1 := by
    have hlt := simple_walk_length_lt hqnd
    omega
  have hqw_int : walkWeight q ≤ walkWeight (e :: p) := by
    simp only [zero_mul, add_zero] at hqw
    exact Int.cast_le.mp hqw
  have hle := bfIter_le_walk H (n - 1) v q hq_walk hq_len
  change bfIter H (n - 1) v ≤ e.weight + bfIter H (n - 1) e.target
  rw [← hwp]
  dsimp only [walkWeight] at hqw_int
  omega

private theorem exists_progressMeasure_of_player0WinsSimpleCycles {n : ℕ} {G : MeanPayoffGame n}
    {σ : Fin n → Edge n} {u : Fin n} (hwin : Player0WinsSimpleCycles G σ u) :
    ∃ g : Fin n → WithTop ℕ, IsValidProgressMeasure G g ∧ g u ≠ ⊤ := by
  classical
  let H := stratGame G σ hwin.1
  let R : Fin n → Prop := fun v =>
    ∀ (p c : List (Edge n)), IsStratWalkFrom G σ v p →
      IsStratSimpleCycle G σ (walkEnd v p) c → 0 ≤ walkWeight c
  let d : Fin n → ℤ := fun v => bfIter H (n - 1) v
  let g : Fin n → WithTop ℕ := fun v => if R v then (((-d v).toNat : ℕ) : WithTop ℕ) else ⊤
  have hR_step : ∀ v e, R v → IsAllowedEdge G σ v e → R e.target :=
    fun v e hRv he p c hp hc => hRv (e :: p) c ⟨he, hp⟩ hc
  have hd_le_zero : ∀ v, d v ≤ 0 :=
    fun v => bfIter_le_walk H (n - 1) v [] trivial (Nat.zero_le _)
  have hd_ge_neg_cap : ∀ v, -(G.cap : ℤ) ≤ d v := fun v => bfIter_ge_neg_cap H v
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro v
    dsimp only [g]
    split_ifs
    · refine Or.inl (WithTop.coe_le_coe.mpr ?_)
      simp only [Nat.cast_id]
      have h1 := hd_le_zero v
      have h2 := hd_ge_neg_cap v
      omega
    · exact Or.inr rfl
  · intro v
    have hve_allowed : ∀ e, IsAllowedEdge G σ v e →
        energyValidEdge (g v) e.weight (g e.target) := by
      intro e he
      dsimp only [g]
      split_ifs with hRv hRt
      · simp only [energyValidEdge, Nat.cast_id]
        have h1 := hd_le_zero v
        have h2 := hd_le_zero e.target
        have h3 : d v ≤ e.weight + d e.target := bfIter_stratGame_edge hwin.1 hRv he
        omega
      · exact absurd (hR_step v e hRv he) hRt
      · trivial
      · trivial
    cases hown : G.owner v with
    | zero =>
      exact ⟨σ v, hwin.1 v hown, hve_allowed (σ v) ⟨hwin.1 v hown, fun _ => rfl⟩⟩
    | one =>
      exact fun e he => hve_allowed e ⟨he, fun h0 => by simp [hown] at h0⟩
  · have hRu : R u := hwin.2
    simp only [g, hRu, ↓reduceIte]
    exact WithTop.coe_ne_top

private def lassoPlay {n : ℕ} (p c : List (Edge n)) (hcpos : 0 < c.length) (k : ℕ) : Edge n :=
  if hk : k < p.length then p[k]
  else c[(k - p.length) % c.length]'(Nat.mod_lt _ hcpos)

private theorem lassoPlay_vertex_prefix {n : ℕ} {P : Fin n → Edge n → Prop}
    {u : Fin n} {p c : List (Edge n)} (hcpos : 0 < c.length)
    (hp_ew : IsEdgeWalk P u p) :
    ∀ i ≤ p.length, playVertex u (lassoPlay p c hcpos) i = walkEnd u (p.take i) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    dsimp only [playVertex]
    have hlt : i < p.length := by omega
    have hpi : lassoPlay p c hcpos i = p[i] := by simp [lassoPlay, hlt]
    rw [hpi]
    exact (isEdgeWalk_getElem hp_ew i hlt).2

private theorem lassoPlay_vertex_cycle {n : ℕ} {P : Fin n → Edge n → Prop}
    {u : Fin n} {p c : List (Edge n)} (hcpos : 0 < c.length)
    (hp_ew : IsEdgeWalk P u p) (hc_ew : IsEdgeWalk P (walkEnd u p) c)
    (hc_end : walkEnd (walkEnd u p) c = walkEnd u p) :
    ∀ m : ℕ, playVertex u (lassoPlay p c hcpos) (p.length + m) =
      walkEnd (walkEnd u p) (c.take (m % c.length)) := by
  have hmod_succ : ∀ m : ℕ, (m + 1) % c.length = (m % c.length + 1) % c.length := fun m => by
    rw [Nat.add_mod (m % c.length) 1 c.length, Nat.mod_mod, ← Nat.add_mod]
  intro m
  induction m with
  | zero =>
    rw [Nat.add_zero, lassoPlay_vertex_prefix hcpos hp_ew p.length le_rfl, List.take_length]
    simp [walkEnd]
  | succ m ih =>
    rw [← Nat.add_assoc]
    dsimp only [playVertex]
    have hnot : ¬ p.length + m < p.length := by omega
    have hpi : lassoPlay p c hcpos (p.length + m) =
        c[(p.length + m - p.length) % c.length]'(Nat.mod_lt _ hcpos) := by
      simp [lassoPlay, hnot]
    rw [hpi]
    have hidx : (p.length + m - p.length) % c.length = m % c.length := by
      rw [Nat.add_sub_cancel_left]
    have hstep := (isEdgeWalk_getElem hc_ew (m % c.length) (Nat.mod_lt m hcpos)).2
    simp only [hidx]
    rw [hstep]
    by_cases hwrap : m % c.length + 1 = c.length
    · have hmod : (m + 1) % c.length = 0 := by rw [hmod_succ, hwrap, Nat.mod_self]
      rw [hwrap, List.take_length, hc_end, hmod]
      rfl
    · have hlt : m % c.length + 1 < c.length := by
        have hm := Nat.mod_lt m hcpos
        omega
      have hmod : (m + 1) % c.length = m % c.length + 1 := by
        rw [hmod_succ, Nat.mod_eq_of_lt hlt]
      rw [hmod]

private theorem playPrefixSum_add_eq_take {n : ℕ} (q : List (Edge n)) (f : ℕ → Edge n)
    (base : ℕ) (hf : ∀ (i : ℕ) (hi : i < q.length), f (base + i) = q[i])
    (m : ℕ) (hm : m ≤ q.length) :
    playPrefixSum f (base + m) = playPrefixSum f base + walkWeight (q.take m) := by
  induction m with
  | zero => simp [walkWeight]
  | succ m ih =>
    rw [← Nat.add_assoc]
    dsimp only [playPrefixSum]
    rw [ih (by omega), hf m (by omega), List.take_succ_eq_append_getElem (by omega),
      walkWeight_append]
    dsimp only [walkWeight]
    ring

private theorem lasso_play_valid {n : ℕ} {G : MeanPayoffGame n} {σ : Fin n → Edge n}
    {u : Fin n} {p c : List (Edge n)} (hp : IsStratWalkFrom G σ u p)
    (hc : IsStratSimpleCycle G σ (walkEnd u p) c) :
    let hcpos : 0 < c.length := List.length_pos_of_ne_nil hc.2.1
    IsInfinitePlay G σ u (lassoPlay p c hcpos) ∧
      ∀ t : ℕ, playPrefixSum (lassoPlay p c hcpos) (p.length + t * c.length) =
        walkWeight p + (t : ℤ) * walkWeight c := by
  obtain ⟨hc_walk, hc_ne, hc_end, _⟩ := hc
  have hcpos : 0 < c.length := List.length_pos_of_ne_nil hc_ne
  let π := lassoPlay p c hcpos
  have hp_ew := (isStratWalkFrom_iff_isEdgeWalk G σ u p).mp hp
  have hc_ew := (isStratWalkFrom_iff_isEdgeWalk G σ (walkEnd u p) c).mp hc_walk
  have hplay : IsInfinitePlay G σ u π := by
    intro k
    by_cases hk : k < p.length
    · rw [lassoPlay_vertex_prefix hcpos hp_ew k (le_of_lt hk)]
      have hpi : π k = p[k] := by simp [π, lassoPlay, hk]
      rw [hpi]
      exact (isEdgeWalk_getElem hp_ew k hk).1
    · have hkm : k = p.length + (k - p.length) := by omega
      rw [hkm, lassoPlay_vertex_cycle hcpos hp_ew hc_ew hc_end (k - p.length)]
      have hnot : ¬ p.length + (k - p.length) < p.length := by omega
      have hpi : π (p.length + (k - p.length)) =
          c[(p.length + (k - p.length) - p.length) % c.length]'(Nat.mod_lt _ hcpos) := by
        simp [π, lassoPlay, hnot]
      rw [hpi]
      have hidx : (p.length + (k - p.length) - p.length) % c.length =
          (k - p.length) % c.length := by
        rw [Nat.add_sub_cancel_left]
      simp only [hidx]
      exact (isEdgeWalk_getElem hc_ew ((k - p.length) % c.length) (Nat.mod_lt _ hcpos)).1
  have hpref : playPrefixSum π p.length = walkWeight p := by
    have h := playPrefixSum_add_eq_take p π 0 (fun i hi => by simp [π, lassoPlay, hi])
      p.length le_rfl
    simpa [playPrefixSum] using h
  refine ⟨hplay, fun t => ?_⟩
  induction t with
  | zero => simpa using hpref
  | succ t ih =>
    have hstep : p.length + (t + 1) * c.length = (p.length + t * c.length) + c.length := by
      ring
    rw [hstep]
    have hseg := playPrefixSum_add_eq_take c π (p.length + t * c.length) (fun i hi => by
      have hnot : ¬ p.length + t * c.length + i < p.length := by omega
      have hpi : π (p.length + t * c.length + i) =
          c[(p.length + t * c.length + i - p.length) % c.length]'(Nat.mod_lt _ hcpos) := by
        simp [π, lassoPlay, hnot]
      rw [hpi]
      have hmod : (p.length + t * c.length + i - p.length) % c.length = i := by
        rw [show p.length + t * c.length + i - p.length = i + t * c.length by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      simp only [hmod]) c.length le_rfl
    rw [hseg, ih, List.take_length]
    push_cast
    ring

/-- Positional Player-0 soundness and completeness for reachable simple cycles:
`leastProgressMeasure G u ≠ ⊤` iff Player 0 has a positional strategy `σ : Fin n → Edge n`
making every reachable simple cycle non-negative [BrimEtAl2011, Section 3]. -/
theorem leastProgressMeasure_ne_top_iff_player0WinsSimpleCycles {n : ℕ} (G : MeanPayoffGame n)
    (u : Fin n) :
    leastProgressMeasure G u ≠ ⊤ ↔
      ∃ σ : Fin n → Edge n, Player0WinsSimpleCycles G σ u := by
  constructor
  · intro hne
    exact ⟨inducedStrategy0 G (leastProgressMeasure G),
      (leastProgressMeasure_isValid G).reachable_simpleCycle_nonneg hne⟩
  · rintro ⟨σ, hwin⟩
    exact (leastProgressMeasure_ne_top_iff_exists_progressMeasure G u).mpr
      (exists_progressMeasure_of_player0WinsSimpleCycles hwin)

/-- Positional Player-0 soundness and completeness for bounded prefix drops:
`leastProgressMeasure G u ≠ ⊤` iff Player 0 has a positional strategy `σ : Fin n → Edge n`
avoiding prefix drops below `-G.cap` along every infinite play [BrimEtAl2011, Section 3]. -/
theorem leastProgressMeasure_ne_top_iff_player0WinsSafePrefix {n : ℕ} (G : MeanPayoffGame n)
    (u : Fin n) :
    leastProgressMeasure G u ≠ ⊤ ↔
      ∃ σ : Fin n → Edge n, Player0WinsSafePrefix G σ u := by
  constructor
  · intro hne
    exact ⟨inducedStrategy0 G (leastProgressMeasure G),
      (leastProgressMeasure_isValid G).player0WinsSafePrefix hne⟩
  · rintro ⟨σ, hσ⟩
    refine (leastProgressMeasure_ne_top_iff_player0WinsSimpleCycles G u).mpr
      ⟨σ, hσ.1, fun p c hp hc => ?_⟩
    by_contra hneg
    obtain ⟨hplay, hsum⟩ := lasso_play_valid hp hc
    let t : ℕ := (walkWeight p).natAbs + G.cap + 1
    have hsafe := hσ.2 _ hplay (p.length + t * c.length)
    have hval := hsum t
    have hwc : walkWeight c ≤ -1 := by omega
    have hwp : walkWeight p ≤ ((walkWeight p).natAbs : ℤ) := Int.le_natAbs
    have hmul : (t : ℤ) * walkWeight c ≤ -(t : ℤ) := by nlinarith
    have ht : (t : ℤ) = ((walkWeight p).natAbs : ℤ) + (G.cap : ℤ) + 1 := by simp [t]
    linarith

private theorem list_map_sum_eq_sum_count {n : ℕ} (L : List (Fin n)) (f : Fin n → ℕ) :
    (L.map f).sum = ∑ u : Fin n, L.count u * f u := by
  induction L with
  | nil => simp
  | cons v tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hsum : ∑ u : Fin n, (v :: tl).count u * f u =
        ∑ u : Fin n, (tl.count u * f u + if v = u then f u else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hvu : v = u
      · subst hvu
        simp [List.count_cons_self, add_mul]
      · simp [List.count_cons_of_ne hvu, hvu]
    rw [hsum, Finset.sum_add_distrib]
    simp [add_comm]

/-- Per-vertex combinatorial lift-count bound: vertex `u` is lifted at most
`energyRank G.cap (leastProgressMeasure G u)` times in `liftTrace G` (at most `G.cap` when
`leastProgressMeasure G u ≠ ⊤`, and at most `G.cap + 1` when lifted to `⊤`). -/
theorem liftTrace_count_le_rank {n : ℕ} (G : MeanPayoffGame n) (u : Fin n) :
    (liftTrace G).count u ≤ energyRank G.cap (leastProgressMeasure G u) := by
  have h0 : ∀ v : Fin n, IsCapped G.cap ((0 : ℕ) : WithTop ℕ) := fun _ => isCapped_zero G.cap
  rcases liftLoop_invariants G (n * (G.cap + 1)) (fun _ => ((0 : ℕ) : WithTop ℕ)) h0 with
    ⟨_, _, hcnt, _, _⟩
  simpa [liftTrace, leastProgressMeasure, runEnergyLifting, energyRank] using hcnt u

/-- Exact membership characterization of `liftTrace`: a vertex `u` appears in `liftTrace G` if and
only if monotone lifting raises `leastProgressMeasure G u` strictly above `0`. -/
theorem mem_liftTrace_iff_leastProgressMeasure_ne_zero {n : ℕ} (G : MeanPayoffGame n)
    (u : Fin n) :
    u ∈ liftTrace G ↔ leastProgressMeasure G u ≠ ((0 : ℕ) : WithTop ℕ) := by
  constructor
  · intro hmem hzero
    have hpos : 0 < (liftTrace G).count u := List.count_pos_iff.mpr hmem
    have hle0 : (liftTrace G).count u ≤ 0 := by
      simpa [hzero, energyRank] using liftTrace_count_le_rank G u
    omega
  · intro hne
    have h0 : ∀ v : Fin n, IsCapped G.cap ((0 : ℕ) : WithTop ℕ) := fun _ => isCapped_zero G.cap
    rcases liftLoop_invariants G (n * (G.cap + 1)) (fun _ => ((0 : ℕ) : WithTop ℕ)) h0 with
      ⟨_, _, _, _, hmem⟩
    exact hmem u hne

/-- `liftTrace G` is empty if and only if the all-zero assignment is already a valid small energy
progress measure for `G`. -/
theorem liftTrace_eq_nil_iff {n : ℕ} (G : MeanPayoffGame n) :
    liftTrace G = [] ↔ IsValidProgressMeasure G (fun _ => ((0 : ℕ) : WithTop ℕ)) := by
  constructor
  · intro hnil
    have hzero : leastProgressMeasure G = fun _ => ((0 : ℕ) : WithTop ℕ) := by
      funext u
      by_contra hne
      have hmem := (mem_liftTrace_iff_leastProgressMeasure_ne_zero G u).mpr hne
      rw [hnil] at hmem
      cases hmem
    rw [← hzero]
    exact leastProgressMeasure_isValid G
  · intro hvalid
    refine List.eq_nil_iff_forall_not_mem.mpr fun u hmem => ?_
    have hne := (mem_liftTrace_iff_leastProgressMeasure_ne_zero G u).mp hmem
    have hle := leastProgressMeasure_le hvalid u
    cases hm : leastProgressMeasure G u with
    | top =>
      rw [hm] at hle
      exact WithTop.coe_ne_top (top_le_iff.mp hle)
    | coe a =>
      rw [hm] at hle hne
      have ha : a = 0 := Nat.eq_zero_of_le_zero (WithTop.coe_le_coe.mp hle)
      subst ha
      exact hne rfl

/-- Per-vertex winning lift-count bound: if Player 0 has a positional strategy ensuring
non-negative reachable simple cycles from `u`, then `u` is lifted at most
`G.cap = (n - 1) * G.maxWeight` times in `liftTrace G`. -/
theorem liftTrace_count_le_cap_of_winning {n : ℕ} (G : MeanPayoffGame n) (u : Fin n)
    (hu : ∃ σ : Fin n → Edge n, Player0WinsSimpleCycles G σ u) :
    (liftTrace G).count u ≤ G.cap := by
  have hne := (leastProgressMeasure_ne_top_iff_player0WinsSimpleCycles G u).mpr hu
  have hcap := (leastProgressMeasure_isValid G).1 u
  have hle := liftTrace_count_le_rank G u
  cases hl : leastProgressMeasure G u with
  | top => exact absurd hl hne
  | coe a =>
    rw [hl] at hle hcap
    have ha : a ≤ G.cap := le_of_isCapped_coe hcap
    simpa [energyRank] using le_trans hle ha

private theorem liftTrace_weighted_sum_le {n : ℕ} (G : MeanPayoffGame n) (f : Fin n → ℕ)
    (B : ℕ) (hB : ∀ u : Fin n, (liftTrace G).count u ≤ B) :
    ((liftTrace G).map f).sum ≤ (∑ u : Fin n, f u) * B := by
  rw [list_map_sum_eq_sum_count]
  calc
    ∑ u : Fin n, (liftTrace G).count u * f u
      ≤ ∑ u : Fin n, B * f u := Finset.sum_le_sum fun u _ => Nat.mul_le_mul_right _ (hB u)
    _ = (∑ u : Fin n, f u) * B := by
      rw [← Finset.mul_sum, mul_comm]

/-- Global combinatorial lift-count bound obtained by summing `liftTrace_count_le_rank` over
`Fin n` (matching the initial fuel `n * (G.cap + 1)` shown sufficient for validity in
`leastProgressMeasure_isValid`; see `liftTrace_count_le_rank` and
`liftTrace_length_le_of_all_winning` for per-vertex and winning-game bounds strictly below fuel). -/
theorem liftTrace_length_le {n : ℕ} (G : MeanPayoffGame n) :
    (liftTrace G).length ≤ n * ((n - 1) * G.maxWeight + 1) := by
  have h := liftTrace_weighted_sum_le G (fun _ => 1) (G.cap + 1) fun u =>
    le_trans (liftTrace_count_le_rank G u)
      (energyRank_le_of_capped ((leastProgressMeasure_isValid G).1 u))
  simpa [MeanPayoffGame.cap] using h

/-- Winning-game combinatorial lift-count bound: when Player 0 has a positional winning strategy
from every vertex, monotone lifting performs at most `n * ((n - 1) * W)` single-vertex lifts. -/
theorem liftTrace_length_le_of_all_winning {n : ℕ} (G : MeanPayoffGame n)
    (hwin : ∀ u : Fin n, ∃ σ : Fin n → Edge n, Player0WinsSimpleCycles G σ u) :
    (liftTrace G).length ≤ n * ((n - 1) * G.maxWeight) := by
  have h := liftTrace_weighted_sum_le G (fun _ => 1) G.cap fun u =>
    liftTrace_count_le_cap_of_winning G u (hwin u)
  simpa [MeanPayoffGame.cap] using h

/-- Combinatorial upper bound on the sum of outgoing degrees of lifted vertices
(`|E| * ((n - 1) * W + 1)`, equal to `|E|` at `W = 0`; not a machine running-time bound). -/
theorem liftedOutDegreeSum_le {n : ℕ} (G : MeanPayoffGame n) :
    liftedOutDegreeSum G ≤ G.totalEdges * ((n - 1) * G.maxWeight + 1) :=
  liftTrace_weighted_sum_le G (fun u => (G.edges u).length) (G.cap + 1) fun u =>
    le_trans (liftTrace_count_le_rank G u)
      (energyRank_le_of_capped ((leastProgressMeasure_isValid G).1 u))

/-- Winning-game combinatorial upper bound `|E| * ((n - 1) * W)` on the sum of outgoing degrees of
lifted vertices (not a machine running-time bound). -/
theorem liftedOutDegreeSum_le_of_all_winning {n : ℕ} (G : MeanPayoffGame n)
    (hwin : ∀ u : Fin n, ∃ σ : Fin n → Edge n, Player0WinsSimpleCycles G σ u) :
    liftedOutDegreeSum G ≤ G.totalEdges * ((n - 1) * G.maxWeight) :=
  liftTrace_weighted_sum_le G (fun u => (G.edges u).length) G.cap fun u =>
    liftTrace_count_le_cap_of_winning G u (hwin u)

/-! ### 1-player Karp cycle-mean exactness and Bellman–Ford potential duality -/

private theorem exactWalkMin_le_walk {n : ℕ} (G : MeanPayoffGame n) :
    ∀ (k : ℕ) (u : Fin n) (p : List (Edge n)),
      IsWalkFrom G u p → p.length = k → exactWalkMin G k u ≤ walkWeight p := by
  intro k
  induction k with
  | zero =>
    intro u p _ hlen
    cases p with
    | nil => exact le_rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro u p hp hlen
    cases p with
    | nil => simp at hlen
    | cons e rest =>
      have hrest := ih e.target rest hp.2 (Nat.succ.inj hlen)
      have hstep : exactWalkMin G (k + 1) u ≤ e.weight + exactWalkMin G k e.target :=
        List.getD_argmin_le (f := fun e' => e'.weight + exactWalkMin G k e'.target) hp.1 _
      dsimp only [walkWeight]
      linarith

private theorem exists_walk_eq_exactWalkMin {n : ℕ} (G : MeanPayoffGame n) :
    ∀ (k : ℕ) (u : Fin n),
      ∃ p : List (Edge n),
        IsWalkFrom G u p ∧ p.length = k ∧ walkWeight p = exactWalkMin G k u := by
  intro k
  induction k with
  | zero =>
    intro u
    exact ⟨[], trivial, rfl, rfl⟩
  | succ k ih =>
    intro u
    rcases exists_edge_exactWalkStep G (exactWalkMin G k) u with ⟨e, he, hfe⟩
    rcases ih e.target with ⟨p, hp, hlen, hw⟩
    refine ⟨e :: p, ⟨he, hp⟩, congrArg Nat.succ hlen, ?_⟩
    dsimp only [walkWeight]
    rw [hw]
    exact hfe.symm

private theorem exists_simpleCycle_of_cycle {n : ℕ} (G : MeanPayoffGame n) :
    ∀ (k : ℕ) (u : Fin n) (c : List (Edge n)),
      c.length = k → IsWalkFrom G u c → c ≠ [] → walkEnd u c = u →
      ∃ (v : Fin n) (c' : List (Edge n)), IsSimpleCycle G v c' := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u c hlen hc hne hend
    by_cases hnd : (walkStarts u c).Nodup
    · exact ⟨u, c, hc, hne, hend, hnd⟩
    · rcases split_of_not_nodup_starts hnd with ⟨a, b, d, rfl, hb, hd, hbend⟩
      have hc' := (isWalkFrom_iff_isEdgeWalk G u (a ++ b ++ d)).mp hc
      obtain ⟨_, hwb', _⟩ := isEdgeWalk_split_cycle hc' hbend
      have hwb : IsWalkFrom G (walkEnd u a) b :=
        (isWalkFrom_iff_isEdgeWalk G (walkEnd u a) b).mpr hwb'
      have hblt : b.length < k := by
        have hdp : 0 < d.length := List.length_pos_of_ne_nil hd
        simp only [List.length_append] at hlen
        omega
      exact ih b.length hblt (walkEnd u a) b rfl hwb hb hbend

private theorem exists_simpleCycle {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n) :
    ∃ (u : Fin n) (c : List (Edge n)), IsSimpleCycle G u c := by
  obtain ⟨p, hp, hlen, _⟩ := exists_walk_eq_exactWalkMin G n ⟨0, hn⟩
  have hnd : ¬ (walkVertices ⟨0, hn⟩ p).Nodup := fun h => by
    have hlt := simple_walk_length_lt h
    omega
  obtain ⟨a, b, d, rfl, hb, hbend⟩ := split_of_not_nodup_vertices hnd
  have hp' := (isWalkFrom_iff_isEdgeWalk G ⟨0, hn⟩ (a ++ b ++ d)).mp hp
  obtain ⟨_, hwb', _⟩ := isEdgeWalk_split_cycle hp' hbend
  have hwb : IsWalkFrom G (walkEnd ⟨0, hn⟩ a) b :=
    (isWalkFrom_iff_isEdgeWalk G _ b).mpr hwb'
  exact exists_simpleCycle_of_cycle G b.length (walkEnd ⟨0, hn⟩ a) b rfl hwb hb hbend

private theorem walkWeight_natAbs_le {n : ℕ} (G : MeanPayoffGame n) {w : Fin n}
    {p : List (Edge n)} (hp : IsWalkFrom G w p) :
    (walkWeight p).natAbs ≤ p.length * G.maxWeight := by
  induction p generalizing w with
  | nil => simp [walkWeight]
  | cons e rest ih =>
    have h1 := G.weight_bound w e hp.1
    have h2 := ih hp.2
    have hadd := Int.natAbs_add_le e.weight (walkWeight rest)
    dsimp [walkWeight]
    simp only [Nat.add_mul, Nat.one_mul]
    omega

private theorem exists_min_simpleCycle {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n) :
    ∃ (u : Fin n) (c : List (Edge n)), IsSimpleCycle G u c ∧
      ∀ (v : Fin n) (c' : List (Edge n)), IsSimpleCycle G v c' → cycleMean c ≤ cycleMean c' := by
  classical
  let S : Set ℚ := {q | ∃ (u : Fin n) (c : List (Edge n)), IsSimpleCycle G u c ∧ cycleMean c = q}
  have hSne : S.Nonempty := by
    obtain ⟨u, c, hc⟩ := exists_simpleCycle G hn
    exact ⟨cycleMean c, u, c, hc, rfl⟩
  let B : ℕ := n * G.maxWeight
  let f : Fin (2 * B + 1) × Fin n → ℚ := fun x =>
    (((x.1.val : ℤ) - (B : ℤ)) : ℚ) / ((x.2.val + 1 : ℕ) : ℚ)
  let U : Finset ℚ := ((Finset.univ : Finset (Fin (2 * B + 1) × Fin n)).image f).filter (· ∈ S)
  have hmem_U : ∀ q ∈ S, q ∈ U := by
    rintro q ⟨u, c, hc, rfl⟩
    have ⟨hc_walk, hc_ne, _, hc_nd⟩ := hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, ⟨u, c, hc, rfl⟩⟩
    have hclen_pos : 0 < c.length := List.length_pos_of_ne_nil hc_ne
    have hclen_le : c.length ≤ n := by
      have hcard := List.Nodup.length_le_card hc_nd
      rw [walkStarts_length, Fintype.card_fin] at hcard
      exact hcard
    have habs : (walkWeight c).natAbs ≤ B :=
      le_trans (walkWeight_natAbs_le G hc_walk) (Nat.mul_le_mul_right G.maxWeight hclen_le)
    have hi : (walkWeight c + (B : ℤ)).toNat < 2 * B + 1 := by omega
    have hj : c.length - 1 < n := by omega
    refine ⟨(⟨(walkWeight c + (B : ℤ)).toNat, hi⟩, ⟨c.length - 1, hj⟩), Finset.mem_univ _, ?_⟩
    dsimp [f, cycleMean]
    have hnum_z : ((walkWeight c + (B : ℤ)).toNat : ℤ) - (B : ℤ) = walkWeight c := by omega
    have hnum : ((((walkWeight c + (B : ℤ)).toNat : ℤ) - (B : ℤ)) : ℚ) = (walkWeight c : ℚ) := by
      exact_mod_cast hnum_z
    have hden : c.length - 1 + 1 = c.length := by omega
    rw [hden]
    push_cast at hnum ⊢
    rw [hnum]
  have hmin_ne : U.Nonempty := by
    obtain ⟨q, hq⟩ := hSne
    exact ⟨q, hmem_U q hq⟩
  let q₀ := U.min' hmin_ne
  obtain ⟨u, c, hc, hcm⟩ := (Finset.mem_filter.mp (Finset.min'_mem U hmin_ne)).2
  refine ⟨u, c, hc, fun v c' hc' => ?_⟩
  rw [hcm]
  exact Finset.min'_le U (cycleMean c') (hmem_U _ ⟨v, c', hc', rfl⟩)

private theorem exists_short_exactWalkMin_le_walk {n : ℕ} (G : MeanPayoffGame n) {μ : ℚ}
    (hμ : ∀ (u : Fin n) (c : List (Edge n)), IsSimpleCycle G u c → μ ≤ cycleMean c)
    (u : Fin n) (p : List (Edge n)) (hp : IsWalkFrom G u p) :
    ∃ (k : Fin n), k.val ≤ p.length ∧
      (exactWalkMin G k.val u : ℚ) + μ * ((p.length - k.val : ℕ) : ℚ) ≤ (walkWeight p : ℚ) := by
  have hsimple : ∀ (p₁ c : List (Edge n)),
      IsEdgeWalk (fun v e => e ∈ G.edges v) u p₁ →
      IsEdgeWalk (fun v e => e ∈ G.edges v) (walkEnd u p₁) c → c ≠ [] →
      walkEnd (walkEnd u p₁) c = walkEnd u p₁ → (walkStarts (walkEnd u p₁) c).Nodup →
      μ * (c.length : ℚ) ≤ (walkWeight c : ℚ) := by
    intro p₁ c _ hc hne hend hnd
    have hc' : IsSimpleCycle G (walkEnd u p₁) c :=
      ⟨(isWalkFrom_iff_isEdgeWalk G _ c).mpr hc, hne, hend, hnd⟩
    have hcm := hμ (walkEnd u p₁) c hc'
    dsimp [cycleMean] at hcm
    have hpos : (0 : ℚ) < (c.length : ℚ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
    exact (le_div_iff₀ hpos).mp hcm
  rcases exists_simple_walk_rat_le hsimple p.length p rfl
      ((isWalkFrom_iff_isEdgeWalk G u p).mp hp) with
    ⟨q, hq, hqnd, _, hqle, hqw⟩
  have hqlt : q.length < n := simple_walk_length_lt hqnd
  have hqmin : exactWalkMin G q.length u ≤ walkWeight q :=
    exactWalkMin_le_walk G q.length u q ((isWalkFrom_iff_isEdgeWalk G u q).mpr hq) rfl
  exact ⟨⟨q.length, hqlt⟩, hqle, by cast_linarith⟩

private theorem le_karpMinCycleMean_of_simpleCycles {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n)
    {μ : ℚ} (hμ : ∀ (u : Fin n) (c : List (Edge n)), IsSimpleCycle G u c → μ ≤ cycleMean c) :
    μ ≤ karpMinCycleMean G hn := by
  have hvert : ∀ u : Fin n, μ ≤ karpVertexRatio G hn u := by
    intro u
    rcases exists_walk_eq_exactWalkMin G n u with ⟨p, hp, hlen, hwp⟩
    rcases exists_short_exactWalkMin_le_walk G hμ u p hp with ⟨k, _, hqw⟩
    have hpos : (0 : ℚ) < ((n - k.val : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hratio : μ ≤ ((exactWalkMin G n u - exactWalkMin G k.val u : ℤ) : ℚ) /
        ((n - k.val : ℕ) : ℚ) := by
      rw [le_div_iff₀ hpos]
      rw [hlen] at hqw
      rw [← hwp]
      cast_linarith
    have hle_kvr : ((exactWalkMin G n u - exactWalkMin G k.val u : ℤ) : ℚ) /
        ((n - k.val : ℕ) : ℚ) ≤ karpVertexRatio G hn u :=
      List.mem_le_foldl_max (List.mem_map_of_mem (List.mem_finRange k))
    exact le_trans hratio hle_kvr
  exact hvert (((List.finRange n).argmin (karpVertexRatio G hn)).getD ⟨0, hn⟩)

private def karpPotential {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n) (μ : ℚ) (u : Fin n) : ℚ :=
  let term : Fin n → ℚ := fun k => (exactWalkMin G k.val u : ℚ) - μ * (k.val : ℚ)
  term (((List.finRange n).argmin term).getD ⟨0, hn⟩)

private theorem karpPotential_le_fin {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n) (μ : ℚ)
    (u k : Fin n) :
    karpPotential G hn μ u ≤ (exactWalkMin G k.val u : ℚ) - μ * (k.val : ℚ) :=
  List.getD_argmin_le (f := fun j : Fin n => (exactWalkMin G j.val u : ℚ) - μ * (j.val : ℚ))
    (List.mem_finRange k) ⟨0, hn⟩

private theorem karpPotential_attained {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n) (μ : ℚ)
    (u : Fin n) :
    ∃ k : Fin n, karpPotential G hn μ u = (exactWalkMin G k.val u : ℚ) - μ * (k.val : ℚ) :=
  ⟨_, rfl⟩

private theorem karpPotential_le_walk {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n) {μ : ℚ}
    (hμ : ∀ (v : Fin n) (c' : List (Edge n)), IsSimpleCycle G v c' → μ ≤ cycleMean c')
    (u : Fin n) (p : List (Edge n)) (hp : IsWalkFrom G u p) :
    karpPotential G hn μ u ≤ (walkWeight p : ℚ) - μ * (p.length : ℚ) := by
  obtain ⟨k, hkle, hqw⟩ := exists_short_exactWalkMin_le_walk G hμ u p hp
  have hFk := karpPotential_le_fin G hn μ u k
  have hsub : ((p.length - k.val : ℕ) : ℚ) = (p.length : ℚ) - (k.val : ℚ) := Nat.cast_sub hkle
  rw [hsub] at hqw
  linarith

private theorem karpPotential_le_exact {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n) {μ : ℚ}
    (hμ : ∀ (v : Fin n) (c' : List (Edge n)), IsSimpleCycle G v c' → μ ≤ cycleMean c')
    (u : Fin n) (k : ℕ) :
    karpPotential G hn μ u ≤ (exactWalkMin G k u : ℚ) - μ * (k : ℚ) := by
  obtain ⟨p, hp, hlen, hwp⟩ := exists_walk_eq_exactWalkMin G k u
  have h := karpPotential_le_walk G hn hμ u p hp
  rwa [hlen, hwp] at h

private theorem karpPotential_edge {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n) {μ : ℚ}
    (hμ : ∀ (v : Fin n) (c' : List (Edge n)), IsSimpleCycle G v c' → μ ≤ cycleMean c')
    (u : Fin n) (e : Edge n) (he : e ∈ G.edges u) :
    karpPotential G hn μ u ≤ (e.weight : ℚ) - μ + karpPotential G hn μ e.target := by
  obtain ⟨k, hFk⟩ := karpPotential_attained G hn μ e.target
  obtain ⟨p, hp, hlen, hwp⟩ := exists_walk_eq_exactWalkMin G k.val e.target
  have h := karpPotential_le_walk G hn hμ u (e :: p) ⟨he, hp⟩
  simp only [walkWeight, Int.cast_add, List.length_cons, hlen, Nat.cast_add, Nat.cast_one] at h
  rw [hwp] at h
  linarith

private theorem karpPotential_walk_diff {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n) {μ : ℚ}
    (hμ : ∀ (v : Fin n) (c' : List (Edge n)), IsSimpleCycle G v c' → μ ≤ cycleMean c')
    (v : Fin n) (q : List (Edge n)) (hq : IsWalkFrom G v q) :
    karpPotential G hn μ v ≤
      (walkWeight q : ℚ) - μ * (q.length : ℚ) + karpPotential G hn μ (walkEnd v q) := by
  induction q generalizing v with
  | nil => simp [walkWeight, walkEnd]
  | cons e rest ih =>
    have h1 := karpPotential_edge G hn hμ v e hq.1
    have h2 := ih e.target hq.2
    simp only [walkWeight, Int.cast_add, List.length_cons, Nat.cast_add, Nat.cast_one, walkEnd]
    linarith

private theorem karpPotential_tight_on_min_cycle {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n)
    {u₀ : Fin n} {c₀ : List (Edge n)} (hc₀ : IsSimpleCycle G u₀ c₀)
    (hmin : ∀ (v : Fin n) (c' : List (Edge n)), IsSimpleCycle G v c' →
      cycleMean c₀ ≤ cycleMean c')
    (i : ℕ) (hi : i < c₀.length) :
    karpPotential G hn (cycleMean c₀) (walkEnd u₀ (c₀.take i)) =
      ((c₀[i]).weight : ℚ) - cycleMean c₀ +
        karpPotential G hn (cycleMean c₀) (walkEnd u₀ (c₀.take (i + 1))) := by
  have ⟨hc₀_walk, hc₀_ne, hc₀_end, _⟩ := hc₀
  have hc₀_ew := (isWalkFrom_iff_isEdgeWalk G u₀ c₀).mp hc₀_walk
  have hsplit : c₀ = c₀.take i ++ [c₀[i]] ++ c₀.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi,
      List.take_append_drop]
  have hc_ew := hc₀_ew
  rw [hsplit] at hc_ew
  have hw1 : IsWalkFrom G u₀ (c₀.take i) :=
    (isWalkFrom_iff_isEdgeWalk G _ _).mpr ((isEdgeWalk_append _ _ _).mp
      ((isEdgeWalk_append _ _ _).mp hc_ew).1).1
  have hstep := isEdgeWalk_getElem hc₀_ew i hi
  have hw3 : IsWalkFrom G (walkEnd u₀ (c₀.take (i + 1))) (c₀.drop (i + 1)) := by
    have h3 := ((isEdgeWalk_append _ _ _).mp hc_ew).2
    rw [walkEnd_append] at h3
    have hmid : walkEnd (walkEnd u₀ (c₀.take i)) [c₀[i]] = walkEnd u₀ (c₀.take (i + 1)) :=
      hstep.2
    rw [hmid] at h3
    exact (isWalkFrom_iff_isEdgeWalk G _ _).mpr h3
  have hle1 := karpPotential_walk_diff G hn hmin u₀ (c₀.take i) hw1
  have hle2 := karpPotential_edge G hn hmin (walkEnd u₀ (c₀.take i)) c₀[i] hstep.1
  rw [hstep.2] at hle2
  have hle3 := karpPotential_walk_diff G hn hmin (walkEnd u₀ (c₀.take (i + 1)))
    (c₀.drop (i + 1)) hw3
  have hend3 : walkEnd (walkEnd u₀ (c₀.take (i + 1))) (c₀.drop (i + 1)) = u₀ := by
    have h := hc₀_end
    rw [hsplit, walkEnd_append, walkEnd_append] at h
    have hmid : walkEnd (walkEnd u₀ (c₀.take i)) [c₀[i]] = walkEnd u₀ (c₀.take (i + 1)) :=
      hstep.2
    rwa [hmid] at h
  rw [hend3] at hle3
  have hwsum : walkWeight c₀ =
      walkWeight (c₀.take i) + (c₀[i]).weight + walkWeight (c₀.drop (i + 1)) := by
    conv_lhs => rw [hsplit]
    rw [walkWeight_append, walkWeight_append]
    simp [walkWeight]
  have hlensum : c₀.length = (c₀.take i).length + 1 + (c₀.drop (i + 1)).length := by
    simp only [List.length_take, List.length_drop]
    omega
  have hμlen : (walkWeight c₀ : ℚ) = cycleMean c₀ * (c₀.length : ℚ) := by
    dsimp only [cycleMean]
    have hne : (c₀.length : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hc₀_ne).ne'
    field_simp [hne]
  have hlenq : (c₀.length : ℚ) = ((c₀.take i).length : ℚ) + 1 +
      ((c₀.drop (i + 1)).length : ℚ) := by exact_mod_cast hlensum
  rw [hlenq, mul_add, mul_add, mul_one] at hμlen
  cast_linarith [hwsum]

private theorem karpPotential_back_walk {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n)
    {u₀ : Fin n} {c₀ : List (Edge n)} (hc₀ : IsSimpleCycle G u₀ c₀)
    (hmin : ∀ (v : Fin n) (c' : List (Edge n)), IsSimpleCycle G v c' →
      cycleMean c₀ ≤ cycleMean c') (m : ℕ) :
    ∃ (j : ℕ) (_ : j < c₀.length) (q : List (Edge n)),
      IsWalkFrom G (walkEnd u₀ (c₀.take j)) q ∧ q.length = m ∧
      walkEnd (walkEnd u₀ (c₀.take j)) q = u₀ ∧
      karpPotential G hn (cycleMean c₀) (walkEnd u₀ (c₀.take j)) =
        (walkWeight q : ℚ) - cycleMean c₀ * (m : ℚ) + karpPotential G hn (cycleMean c₀) u₀ := by
  have ⟨hc₀_walk, hc₀_ne, hc₀_end, _⟩ := hc₀
  have hc₀_ew := (isWalkFrom_iff_isEdgeWalk G u₀ c₀).mp hc₀_walk
  induction m with
  | zero =>
    exact ⟨0, List.length_pos_of_ne_nil hc₀_ne, [], trivial, rfl, rfl,
      by simp [walkWeight, walkEnd]⟩
  | succ m ih =>
    obtain ⟨j, hj, q, hq, hqlen, hqend, hqF⟩ := ih
    let j' := if j = 0 then c₀.length - 1 else j - 1
    have hj' : j' < c₀.length := by
      dsimp only [j']
      split_ifs <;> omega
    have hstep := isEdgeWalk_getElem hc₀_ew j' hj'
    have hnext : walkEnd u₀ (c₀.take (j' + 1)) = walkEnd u₀ (c₀.take j) := by
      dsimp only [j']
      split_ifs with h0
      · subst h0
        rw [show c₀.length - 1 + 1 = c₀.length by omega, List.take_length, hc₀_end]
        rfl
      · rw [show j - 1 + 1 = j by omega]
    refine ⟨j', hj', c₀[j'] :: q, ⟨hstep.1, ?_⟩, by simp [hqlen], ?_, ?_⟩
    · rwa [hstep.2, hnext]
    · dsimp only [walkEnd]
      rwa [hstep.2, hnext]
    · have ht := karpPotential_tight_on_min_cycle G hn hc₀ hmin j' hj'
      rw [hnext] at ht
      simp only [walkWeight, Int.cast_add, Nat.cast_add, Nat.cast_one]
      linarith

private theorem karpMinCycleMean_le_of_min_simpleCycle {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n)
    {u₀ : Fin n} {c₀ : List (Edge n)} (hc₀ : IsSimpleCycle G u₀ c₀)
    (hmin : ∀ (v : Fin n) (c' : List (Edge n)), IsSimpleCycle G v c' →
      cycleMean c₀ ≤ cycleMean c') :
    karpMinCycleMean G hn ≤ cycleMean c₀ := by
  let μ := cycleMean c₀
  obtain ⟨r, hFr⟩ := karpPotential_attained G hn μ u₀
  obtain ⟨p₀, hp₀, hp₀len, hp₀w⟩ := exists_walk_eq_exactWalkMin G r.val u₀
  obtain ⟨j, _, q, hq, hqlen, hqend, hqF⟩ := karpPotential_back_walk G hn hc₀ hmin (n - r.val)
  let uq := walkEnd u₀ (c₀.take j)
  have hqp_walk : IsWalkFrom G uq (q ++ p₀) :=
    (isWalkFrom_iff_isEdgeWalk G uq (q ++ p₀)).mpr
      ((isEdgeWalk_append uq q p₀).mpr
        ⟨(isWalkFrom_iff_isEdgeWalk G uq q).mp hq,
          hqend ▸ (isWalkFrom_iff_isEdgeWalk G u₀ p₀).mp hp₀⟩)
  have hqp_len : (q ++ p₀).length = n := by
    simp only [List.length_append, hqlen, hp₀len]
    omega
  have hmin_n : exactWalkMin G n uq ≤ walkWeight (q ++ p₀) :=
    exactWalkMin_le_walk G n uq (q ++ p₀) hqp_walk hqp_len
  have hFuq : (exactWalkMin G n uq : ℚ) - μ * (n : ℚ) ≤ karpPotential G hn μ uq := by
    have hsub : ((n - r.val : ℕ) : ℚ) = (n : ℚ) - (r.val : ℚ) := Nat.cast_sub (le_of_lt r.isLt)
    have hwa : (walkWeight (q ++ p₀) : ℚ) = (walkWeight q : ℚ) + (walkWeight p₀ : ℚ) := by
      rw [walkWeight_append, Int.cast_add]
    have hqF' : karpPotential G hn μ uq =
        (walkWeight q : ℚ) - μ * ((n - r.val : ℕ) : ℚ) + karpPotential G hn μ u₀ := hqF
    rw [hsub] at hqF'
    cast_linarith [hmin_n, hp₀w]
  have hratio_le : ∀ k : Fin n,
      ((exactWalkMin G n uq - exactWalkMin G k.val uq : ℤ) : ℚ) /
        ((n - k.val : ℕ) : ℚ) ≤ μ := by
    intro k
    have hpos : (0 : ℚ) < ((n - k.val : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hpos]
    have hFk := karpPotential_le_exact G hn hmin uq k.val
    have hsub : ((n - k.val : ℕ) : ℚ) = (n : ℚ) - (k.val : ℚ) := Nat.cast_sub (le_of_lt k.isLt)
    rw [hsub]
    cast_linarith
  have hkvr : karpVertexRatio G hn uq ≤ μ := by
    refine List.foldl_max_le (hratio_le ⟨0, hn⟩) fun y hy => ?_
    rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
    exact hratio_le k
  have hle_min : karpMinCycleMean G hn ≤ karpVertexRatio G hn uq :=
    List.getD_argmin_le (f := karpVertexRatio G hn) (List.mem_finRange uq) ⟨0, hn⟩
  exact le_trans hle_min hkvr

/-- Karp lower bound: `karpMinCycleMean G hn` lies below every simple cycle mean in `G`
(sink-free reversed-walk variant of [Karp1978]). -/
theorem karpMinCycleMean_le_cycleMean {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n)
    (u : Fin n) (c : List (Edge n)) (hc : IsSimpleCycle G u c) :
    karpMinCycleMean G hn ≤ cycleMean c := by
  rcases exists_min_simpleCycle G hn with ⟨u₀, c₀, hc₀, hmin⟩
  exact le_trans (karpMinCycleMean_le_of_min_simpleCycle G hn hc₀ hmin) (hmin u c hc)

/-- Karp exactness: `karpMinCycleMean G hn` is attained by an actual simple cycle in `G`
(sink-free reversed-walk variant of [Karp1978]). -/
theorem exists_simpleCycle_cycleMean_eq_karpMinCycleMean {n : ℕ} (G : MeanPayoffGame n)
    (hn : 0 < n) :
    ∃ (u : Fin n) (c : List (Edge n)), IsSimpleCycle G u c ∧
      cycleMean c = karpMinCycleMean G hn := by
  rcases exists_min_simpleCycle G hn with ⟨u₀, c₀, hc₀, hmin⟩
  refine ⟨u₀, c₀, hc₀, le_antisymm ?_ ?_⟩
  · exact le_karpMinCycleMean_of_simpleCycles G hn hmin
  · exact karpMinCycleMean_le_of_min_simpleCycle G hn hc₀ hmin

private theorem walkWeight_ge_sub_of_potential {n : ℕ} {G : MeanPayoffGame n} {φ : Fin n → ℤ}
    (hφ : IsValidPotential G φ) {u : Fin n} {p : List (Edge n)} (hp : IsWalkFrom G u p) :
    φ (walkEnd u p) ≤ φ u + walkWeight p := by
  induction p generalizing u with
  | nil => simp [walkWeight, walkEnd]
  | cons e rest ih =>
    have h1 := hφ u e hp.1
    have h2 := ih hp.2
    dsimp only [walkWeight, walkEnd]
    linarith

private theorem walkWeight_nonneg_of_cycleMean_nonneg {n : ℕ} {c : List (Edge n)}
    (hne : c ≠ []) (hcm : 0 ≤ cycleMean c) : 0 ≤ walkWeight c := by
  dsimp only [cycleMean] at hcm
  have hpos : (0 : ℚ) < (c.length : ℚ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
  have hq : (0 : ℚ) ≤ (walkWeight c : ℚ) := by
    have h := (le_div_iff₀ hpos).mp hcm
    linarith
  exact_mod_cast hq

/-- If every simple cycle in `G` has non-negative weight, the `(n - 1)`-round Bellman–Ford witness
`bellmanFordPotential G` is a valid integer potential [Bellman1958] [CLRS2009, Section 24.4]. -/
theorem bellmanFordPotential_valid_of_nonneg_simpleCycles {n : ℕ} (G : MeanPayoffGame n)
    (hcyc : ∀ (u : Fin n) (c : List (Edge n)), IsSimpleCycle G u c → 0 ≤ walkWeight c) :
    IsValidPotential G (bellmanFordPotential G) := by
  intro u e he
  rcases exists_walk_eq_bfIter G (n - 1) e.target with ⟨p, hp, _, hwp⟩
  have hμ : ∀ (v : Fin n) (c : List (Edge n)), IsSimpleCycle G v c → (0 : ℚ) ≤ cycleMean c :=
    fun v c hc => div_nonneg (by exact_mod_cast hcyc v c hc) (Nat.cast_nonneg _)
  rcases exists_short_exactWalkMin_le_walk G hμ u (e :: p) ⟨he, hp⟩ with ⟨k, _, hqw⟩
  simp only [zero_mul, add_zero] at hqw
  have hq_int : exactWalkMin G k.val u ≤ walkWeight (e :: p) := Int.cast_le.mp hqw
  rcases exists_walk_eq_exactWalkMin G k.val u with ⟨q, hq, hqlen, hqw_eq⟩
  have hbf : bfIter G (n - 1) u ≤ exactWalkMin G k.val u := by
    rw [← hqw_eq]
    exact bfIter_le_walk G (n - 1) u q hq (by omega)
  dsimp only [bellmanFordPotential]
  dsimp only [walkWeight] at hq_int
  omega

private theorem karpMinCycleMean_nonneg_of_potential {n : ℕ} {G : MeanPayoffGame n} (hn : 0 < n)
    {φ : Fin n → ℤ} (hφ : IsValidPotential G φ) : 0 ≤ karpMinCycleMean G hn := by
  obtain ⟨u, c, ⟨hc_walk, _, hc_end, _⟩, hcm⟩ :=
    exists_simpleCycle_cycleMean_eq_karpMinCycleMean G hn
  rw [← hcm]
  have hpot := walkWeight_ge_sub_of_potential hφ hc_walk
  rw [hc_end] at hpot
  have hw : 0 ≤ walkWeight c := by omega
  dsimp only [cycleMean]
  exact div_nonneg (by exact_mod_cast hw) (Nat.cast_nonneg _)

/-- Computable `(n - 1)`-round Bellman–Ford 1-player potential duality: `0 ≤ karpMinCycleMean G hn`
iff `bellmanFordPotential G` is a valid integer potential [CLRS2009, Section 24.4]. -/
theorem karpMinCycleMean_nonneg_iff_bellmanFordPotential {n : ℕ} (G : MeanPayoffGame n)
    (hn : 0 < n) :
    0 ≤ karpMinCycleMean G hn ↔ IsValidPotential G (bellmanFordPotential G) := by
  constructor
  · intro hnonneg
    refine bellmanFordPotential_valid_of_nonneg_simpleCycles G fun u c hc => ?_
    exact walkWeight_nonneg_of_cycleMean_nonneg hc.2.1
      (le_trans hnonneg (karpMinCycleMean_le_cycleMean G hn u c hc))
  · exact karpMinCycleMean_nonneg_of_potential hn

/-- 1-player potential duality: `0 ≤ karpMinCycleMean G hn` iff an integer potential
`φ u + w(u, v) ≥ φ v` exists [Karp1978] [CLRS2009, Section 24.4]. -/
theorem karpMinCycleMean_nonneg_iff_exists_potential {n : ℕ} (G : MeanPayoffGame n)
    (hn : 0 < n) :
    0 ≤ karpMinCycleMean G hn ↔ ∃ φ : Fin n → ℤ, IsValidPotential G φ :=
  ⟨fun h => ⟨bellmanFordPotential G,
      (karpMinCycleMean_nonneg_iff_bellmanFordPotential G hn).mp h⟩,
    fun ⟨_, hφ⟩ => karpMinCycleMean_nonneg_of_potential hn hφ⟩

/-! ### Rational threshold-game scaling reduction -/

private theorem scaleEdge_inj {n : ℕ} {p : ℤ} {q : ℕ} (hq : 0 < q) :
    Function.Injective (scaleEdge (n := n) p q) := by
  rintro ⟨t₁, w₁⟩ ⟨t₂, w₂⟩ h
  simp only [scaleEdge, Edge.mk.injEq] at h
  have hq' : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hw : w₁ = w₂ := mul_left_cancel₀ hq' (by omega : (q : ℤ) * w₁ = (q : ℤ) * w₂)
  exact congrArg₂ Edge.mk h.1 hw

private theorem thresholdGame_edges_eq {n : ℕ} (G : MeanPayoffGame n) (p : ℤ) (q : ℕ)
    (u : Fin n) :
    (thresholdGame G p q).edges u = (G.edges u).map (scaleEdge p q) :=
  rfl

private theorem walkEnd_map_scaleEdge {n : ℕ} (p : ℤ) (q : ℕ)
    (u : Fin n) (c : List (Edge n)) :
    walkEnd u (c.map (scaleEdge p q)) = walkEnd u c := by
  induction c generalizing u with
  | nil => rfl
  | cons e rest ih => exact ih e.target

private theorem walkStarts_map_scaleEdge {n : ℕ} (p : ℤ) (q : ℕ)
    (u : Fin n) (c : List (Edge n)) :
    walkStarts u (c.map (scaleEdge p q)) = walkStarts u c := by
  induction c generalizing u with
  | nil => rfl
  | cons e rest ih => simp [walkStarts, scaleEdge, ih]

private theorem walkWeight_map_scaleEdge {n : ℕ} (p : ℤ) (q : ℕ) (c : List (Edge n)) :
    walkWeight (c.map (scaleEdge p q)) = (q : ℤ) * walkWeight c - (c.length : ℤ) * p := by
  induction c with
  | nil => simp [walkWeight]
  | cons e rest ih =>
    simp only [List.map_cons, walkWeight, scaleEdge, ih, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    ring

private theorem threshold_cycle_nonneg_iff {n : ℕ} {p : ℤ} {q : ℕ} (hq : 0 < q)
    {c : List (Edge n)} (hne : c ≠ []) :
    (p : ℚ) / (q : ℚ) ≤ cycleMean c ↔ 0 ≤ walkWeight (c.map (scaleEdge p q)) := by
  have hqpos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  have hcpos : (0 : ℚ) < (c.length : ℚ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
  rw [walkWeight_map_scaleEdge]
  dsimp only [cycleMean]
  rw [div_le_div_iff₀ hqpos hcpos]
  constructor
  · intro h
    have hq' : (0 : ℚ) ≤ ((q : ℤ) * walkWeight c - (c.length : ℤ) * p : ℤ) := by
      cast_linarith
    exact_mod_cast hq'
  · intro h
    cast_linarith

private theorem isWalkFrom_threshold_iff {n : ℕ} (G : MeanPayoffGame n)
    {p : ℤ} {q : ℕ} (hq : 0 < q) (u : Fin n) (c : List (Edge n)) :
    IsWalkFrom (thresholdGame G p q) u (c.map (scaleEdge p q)) ↔ IsWalkFrom G u c := by
  induction c generalizing u with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, IsWalkFrom, thresholdGame_edges_eq]
    rw [List.mem_map_of_injective (scaleEdge_inj hq)]
    exact and_congr_right fun _ => ih e.target

private theorem exists_preimage_walk_threshold {n : ℕ} (G : MeanPayoffGame n)
    (p : ℤ) (q : ℕ) (u : Fin n) (c' : List (Edge n))
    (hc' : IsWalkFrom (thresholdGame G p q) u c') :
    ∃ c : List (Edge n), c' = c.map (scaleEdge p q) ∧ IsWalkFrom G u c := by
  induction c' generalizing u with
  | nil => exact ⟨[], rfl, trivial⟩
  | cons e' rest' ih =>
    rcases List.mem_map.mp (thresholdGame_edges_eq G p q u ▸ hc'.1) with ⟨e, he, rfl⟩
    rcases ih e.target hc'.2 with ⟨rest, rfl, hrest⟩
    exact ⟨e :: rest, rfl, he, hrest⟩

private theorem isStratWalkFrom_threshold_iff {n : ℕ} (G : MeanPayoffGame n)
    {p : ℤ} {q : ℕ} (hq : 0 < q) (σ : Fin n → Edge n) (u : Fin n) (c : List (Edge n)) :
    IsStratWalkFrom (thresholdGame G p q) (fun v => scaleEdge p q (σ v)) u
      (c.map (scaleEdge p q)) ↔ IsStratWalkFrom G σ u c := by
  induction c generalizing u with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, IsStratWalkFrom, IsAllowedEdge, thresholdGame_edges_eq]
    change (_ ∧ (G.owner u = Player.zero → _)) ∧ _ ↔ _
    rw [List.mem_map_of_injective (scaleEdge_inj hq), (scaleEdge_inj hq).eq_iff]
    exact and_congr_right fun _ => ih e.target

private theorem exists_preimage_stratWalk_threshold {n : ℕ} (G : MeanPayoffGame n)
    {p : ℤ} {q : ℕ} (hq : 0 < q) (σ : Fin n → Edge n) (u : Fin n) (c' : List (Edge n))
    (hc' : IsStratWalkFrom (thresholdGame G p q) (fun v => scaleEdge p q (σ v)) u c') :
    ∃ c : List (Edge n), c' = c.map (scaleEdge p q) ∧ IsStratWalkFrom G σ u c := by
  induction c' generalizing u with
  | nil => exact ⟨[], rfl, trivial⟩
  | cons e' rest' ih =>
    rcases List.mem_map.mp (thresholdGame_edges_eq G p q u ▸ hc'.1.1) with ⟨e, he, rfl⟩
    have hallow : IsAllowedEdge G σ u e :=
      ⟨he, fun h0 => scaleEdge_inj hq (hc'.1.2 h0)⟩
    rcases ih e.target hc'.2 with ⟨rest, rfl, hrest⟩
    exact ⟨e :: rest, rfl, hallow, hrest⟩

private theorem exists_preimage_strategy_threshold {n : ℕ} (G : MeanPayoffGame n)
    {p : ℤ} {q : ℕ} {σ' : Fin n → Edge n}
    (hσ'v : IsValidStrategy0 (thresholdGame G p q) σ') :
    ∃ σ : Fin n → Edge n, IsValidStrategy0 G σ ∧
      ∀ (w : Fin n) (qwalk : List (Edge n)),
        IsStratWalkFrom (thresholdGame G p q) (fun v => scaleEdge p q (σ v)) w qwalk →
        IsStratWalkFrom (thresholdGame G p q) σ' w qwalk := by
  classical
  have hex : ∀ v : Fin n, ∃ e : Edge n,
      (G.owner v = Player.zero → e ∈ G.edges v ∧ scaleEdge p q e = σ' v) := by
    intro v
    by_cases h0 : G.owner v = Player.zero
    · rcases List.mem_map.mp (thresholdGame_edges_eq G p q v ▸ hσ'v v h0) with ⟨e, he, hse⟩
      exact ⟨e, fun _ => ⟨he, hse⟩⟩
    · exact ⟨⟨v, 0⟩, fun h => absurd h h0⟩
  let σ : Fin n → Edge n := fun v => Classical.choose (hex v)
  have hσv : IsValidStrategy0 G σ := fun v hv => (Classical.choose_spec (hex v) hv).1
  have hσeq : ∀ v, G.owner v = Player.zero → scaleEdge p q (σ v) = σ' v :=
    fun v hv => (Classical.choose_spec (hex v) hv).2
  refine ⟨σ, hσv, fun w qwalk hqwalk => ?_⟩
  induction qwalk generalizing w with
  | nil => trivial
  | cons e rest ih =>
    refine ⟨⟨hqwalk.1.1, fun h0 => ?_⟩, ih e.target hqwalk.2⟩
    have h1 := hqwalk.1.2 h0
    dsimp only at h1
    rw [h1, hσeq w h0]

/-- Positional Player-0 threshold reduction: Player 0 has a positional strategy `σ : Fin n → Edge n`
guaranteeing reachable simple-cycle mean `≥ p / q` (`0 < q`) from `u` iff
`leastProgressMeasure (thresholdGame G p q) u ≠ ⊤` [ZwickPaterson1996] [BrimEtAl2011]. -/
theorem player0WinsThreshold_iff_leastProgressMeasure_ne_top {n : ℕ} (G : MeanPayoffGame n)
    (p : ℤ) (q : ℕ) (hq : 0 < q) (u : Fin n) :
    (∃ σ : Fin n → Edge n, Player0WinsThreshold G p q σ u) ↔
      leastProgressMeasure (thresholdGame G p q) u ≠ ⊤ := by
  rw [leastProgressMeasure_ne_top_iff_player0WinsSimpleCycles]
  constructor
  · rintro ⟨σ, _, hσv, hσw⟩
    refine ⟨fun v => scaleEdge p q (σ v), ?_, ?_⟩
    · intro v hv
      rw [thresholdGame_edges_eq]
      exact List.mem_map_of_mem (hσv v hv)
    · intro pwalk' c' hp' hc'
      obtain ⟨pwalk, rfl, hp⟩ := exists_preimage_stratWalk_threshold G hq σ u pwalk' hp'
      rw [walkEnd_map_scaleEdge] at hc'
      obtain ⟨hc'_walk, hc'_ne, hc'_end, hc'_nd⟩ := hc'
      obtain ⟨c, rfl, hcw⟩ :=
        exists_preimage_stratWalk_threshold G hq σ (walkEnd u pwalk) c' hc'_walk
      have hne : c ≠ [] := fun h => hc'_ne (by simp [h])
      have hend : walkEnd (walkEnd u pwalk) c = walkEnd u pwalk := by
        simpa [walkEnd_map_scaleEdge] using hc'_end
      have hnd : (walkStarts (walkEnd u pwalk) c).Nodup := by
        simpa [walkStarts_map_scaleEdge] using hc'_nd
      exact (threshold_cycle_nonneg_iff hq hne).mp (hσw pwalk c hp ⟨hcw, hne, hend, hnd⟩)
  · rintro ⟨σ', hσ'v, hσ'w⟩
    obtain ⟨σ, hσv, hstrat_eq⟩ := exists_preimage_strategy_threshold G hσ'v
    refine ⟨σ, hq, hσv, fun pwalk c hp hc => ?_⟩
    obtain ⟨hc_walk, hc_ne, hc_end, hc_nd⟩ := hc
    have hp' := hstrat_eq u _ ((isStratWalkFrom_threshold_iff G hq σ u pwalk).mpr hp)
    have hc_walk' := hstrat_eq (walkEnd u pwalk) _
      ((isStratWalkFrom_threshold_iff G hq σ (walkEnd u pwalk) c).mpr hc_walk)
    have hc' : IsStratSimpleCycle (thresholdGame G p q) σ'
        (walkEnd u (pwalk.map (scaleEdge p q))) (c.map (scaleEdge p q)) := by
      rw [walkEnd_map_scaleEdge]
      refine ⟨hc_walk', by simp [hc_ne], ?_, ?_⟩
      · rw [walkEnd_map_scaleEdge]
        exact hc_end
      · rw [walkStarts_map_scaleEdge]
        exact hc_nd
    exact (threshold_cycle_nonneg_iff hq hc_ne).mpr (hσ'w _ _ hp' hc')

/-- 1-player rational threshold potential duality via edge scaling `q * w - p` (`0 < q`). -/
theorem threshold_le_karpMinCycleMean_iff_exists_potential {n : ℕ} (G : MeanPayoffGame n)
    (hn : 0 < n) (p : ℤ) (q : ℕ) (hq : 0 < q) :
    (p : ℚ) / (q : ℚ) ≤ karpMinCycleMean G hn ↔
      ∃ φ : Fin n → ℤ, IsValidPotential (thresholdGame G p q) φ := by
  rw [← karpMinCycleMean_nonneg_iff_exists_potential (thresholdGame G p q) hn]
  constructor
  · intro hle
    obtain ⟨u, c', ⟨hc'_walk, hc'_ne, hc'_end, hc'_nd⟩, hcm'⟩ :=
      exists_simpleCycle_cycleMean_eq_karpMinCycleMean (thresholdGame G p q) hn
    rw [← hcm']
    obtain ⟨c, rfl, hc_walk⟩ := exists_preimage_walk_threshold G p q u c' hc'_walk
    have hne : c ≠ [] := fun h => hc'_ne (by simp [h])
    have hc : IsSimpleCycle G u c := by
      refine ⟨hc_walk, hne, ?_, ?_⟩
      · simpa [walkEnd_map_scaleEdge] using hc'_end
      · simpa [walkStarts_map_scaleEdge] using hc'_nd
    have hnonneg : 0 ≤ walkWeight (c.map (scaleEdge p q)) :=
      (threshold_cycle_nonneg_iff hq hne).mp
        (le_trans hle (karpMinCycleMean_le_cycleMean G hn u c hc))
    dsimp only [cycleMean]
    exact div_nonneg (by exact_mod_cast hnonneg) (Nat.cast_nonneg _)
  · intro hnonneg
    obtain ⟨u, c, ⟨hc_walk, hc_ne, hc_end, hc_nd⟩, hcm⟩ :=
      exists_simpleCycle_cycleMean_eq_karpMinCycleMean G hn
    rw [← hcm]
    have hc' : IsSimpleCycle (thresholdGame G p q) u (c.map (scaleEdge p q)) := by
      refine ⟨(isWalkFrom_threshold_iff G hq u c).mpr hc_walk, by simp [hc_ne], ?_, ?_⟩
      · rw [walkEnd_map_scaleEdge]
        exact hc_end
      · rw [walkStarts_map_scaleEdge]
        exact hc_nd
    have hcm' := le_trans hnonneg (karpMinCycleMean_le_cycleMean (thresholdGame G p q) hn u _ hc')
    exact (threshold_cycle_nonneg_iff hq hc_ne).mpr
      (walkWeight_nonneg_of_cycleMean_nonneg (by simp [hc_ne]) hcm')

/-- Computable `(n - 1)`-round Bellman–Ford witness for 1-player rational threshold
`p / q ≤ karpMinCycleMean G hn` (`0 < q`). -/
theorem threshold_le_karpMinCycleMean_iff_bellmanFordPotential {n : ℕ} (G : MeanPayoffGame n)
    (hn : 0 < n) (p : ℤ) (q : ℕ) (hq : 0 < q) :
    (p : ℚ) / (q : ℚ) ≤ karpMinCycleMean G hn ↔
      IsValidPotential (thresholdGame G p q) (bellmanFordPotential (thresholdGame G p q)) := by
  rw [threshold_le_karpMinCycleMean_iff_exists_potential G hn p q hq,
    ← karpMinCycleMean_nonneg_iff_exists_potential (thresholdGame G p q) hn,
    karpMinCycleMean_nonneg_iff_bellmanFordPotential (thresholdGame G p q) hn]

end Cslib.Algorithms.Games.MeanPayoff
