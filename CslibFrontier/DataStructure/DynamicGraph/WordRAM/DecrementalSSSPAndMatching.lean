/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.EvenShiloach.Finalize
public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.NeimanSolomon.DeleteAndAssemble

/-!
# Deterministic Decremental Bounded-Distance SSSP and Fully Dynamic (3/2)-Matching on WordRAM

This umbrella module re-exports two deterministic dynamic graph data structures compiled onto
`Cslib.WordRAM` over `Basis.exact` (lifting instruction-for-instruction to `Basis.standard` via
`StateTransitionImpl.toStandard`):

1. **Weighted Decremental Bounded-Distance SSSP (`evenShiloachImpl`):**
   Following Shiloach and Even [EvenShiloach1981], maintains exact truncated shortest-path distances
   `min (dist_G(source, v)) (capD + 1)` on a directed positively-weighted multigraph under
   initial edge loading (`loadEdge`, `finalize`) followed by arbitrary online `deleteEdge`,
   `increaseWeight`, and `queryDist` operations. Incoming and outgoing adjacency lists are stored
   as immutable singly-linked lists with active tombstones, preserving the incoming scan-cursor
   partition `[prefix, suffix)` without swap-to-tail cursor corruption, while orphaned vertices
   are prioritized via the canonical `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap`
   subroutine (`FibonacciHeap.impl`).
   * `queryDist v`: **worst-case `≤ 12` WordRAM instructions** (`O(1)`), `Modifies ∅`, `ΔΦ = 0`.
   * `deleteEdge` / `increaseWeight`: **`O(log n)` amortized WordRAM instructions** funded by the
     one-time `finalize` preprocessing charge `O((n + mCap) · (capD + 1) · (log n + 1))`.
   * Space: `evenShiloachSpace n mCap = 13 * n + 6 * mCap + 1` words (independent of `capD`).

2. **Fully Dynamic `(3/2)`-Approximate Matching (`neimanSolomonImpl`):**
   An amortized variant after Neiman and Solomon [NeimanSolomon2016], whose Theorem 3.2 bounds each
   update by `O(√(n + m))` in the worst case; that theorem is not proved here. Using the
   Hopcroft–Karp short-augmenting-path approximation bound [HopcroftKarp1973], it maintains a valid
   matching `M` with no length-1 or length-3 augmenting paths (`2 * |M*| ≤ 3 * |M|` for every
   matching `M*` in `G`) under online handle-addressed `insertEdge` and `deleteEdge` updates. Uses
   bounded free-vertex degree (`deg(f) ≤ 2 * Δ`) via pigeonhole surrogate swaps, reciprocal
   `freeNbrs` doubly-linked lists, and `[M_epoch / 2, 2 * M_epoch]` epoch rebuilding scanning the
   compact `activeEdges` array `nsActBase[0 .. nsMCur)` (`nsMCur = |E|`) in `nsShrinkRebuildCode` so
   rebuild work is bounded by `O(|E| + 1)` strictly independent of `n`.
   * `matchedMate u`, `matchingSize`: **worst-case `≤ 10` WordRAM instructions**, `Modifies ∅`.
   * `insertEdge`, `deleteEdge`: **`O(Nat.sqrt |E| + 1)` amortized WordRAM instructions**
     (`neimanSolomon_runsOps_amortized` for operation sequences from the empty graph).

## Main definitions

* `Cslib.DataStructure.DynamicGraph.WeightedArc`, `DecrementalSSSPState`, `DecrementalSSSPOp`,
  `exactTruncatedDist`, `decrementalSSSPSpec`: decremental bounded-distance SSSP specification.
* `Cslib.DataStructure.DynamicGraph.evenShiloachSpace`, `evenShiloachCharge`,
  `evenShiloachSubroutine`, `evenShiloachImpl`: WordRAM Even-Shiloach implementation and
  `StateTransitionImpl` certificate.
* `Cslib.DataStructure.DynamicGraph.UndirectedEdge`, `DynamicMatchingState`,
  `DynamicMatchingOp`, `dynamicMatchingSpec`: fully dynamic `(3/2)`-matching specification.
* `Cslib.DataStructure.DynamicGraph.neimanSolomonSpace`, `neimanSolomonCharge`,
  `neimanSolomonSubroutine`, `neimanSolomonImpl`: WordRAM Neiman-Solomon implementation and
  `StateTransitionImpl` certificate.

## Main results

* `Cslib.DataStructure.DynamicGraph.exactTruncatedDist_eq_of_bellman`: Bellman optimality
  fixed-point uniqueness for exact truncated shortest-path distances.
* `Cslib.DataStructure.DynamicGraph.evenShiloach_queryDist_worstCase`: worst-case `O(1)`
  (`≤ 12` instructions), memory-preserving, zero-potential-change query certificate.
* `Cslib.DataStructure.DynamicGraph.two_mul_opt_le_three_mul_card_of_no_len3_aug`:
  short-augmenting-path `(3/2)`-approximation theorem ([NeimanSolomon2016] §2, [HopcroftKarp1973]).
* `Cslib.DataStructure.DynamicGraph.neimanSolomon_runsOps_amortized`: amortized
  `O(√(|E| + 1))` update bound, summed over any valid operation sequence from the empty graph.
* `Cslib.DataStructure.DynamicGraph.neimanSolomon_matchedMate_worstCase`,
  `Cslib.DataStructure.DynamicGraph.neimanSolomon_matchingSize_worstCase`: worst-case `O(1)`
  read-only query certificates for dynamic matching.

## Implementation notes

The implementation is factored into submodules under `DecrementalSSSPAndMatching/`:

* `LinkedLists`: shared framing lemmas, 1-based indexed singly-linked lists (`IndList`), and
  doubly-linked lists (`DLLInv`).
* `EvenShiloach/{Spec, Program, InitAndScan, Notify, Repair, Finalize}`: decremental
  bounded-distance SSSP public specification, Word-RAM program, scan/notify/repair loops,
  `finalize` relaxation, Bellman uniqueness, and assembled `evenShiloachImpl` / native result
  recoding / worst-case query certificate.
* `NeimanSolomon/{Spec, Program, InitAndQueries, FreeToggleAndEpoch, SettleLow,
  SurrogateAndRebuild, InsertEdge, DeleteAndAssemble}`: dynamic matching public specification,
  Word-RAM program, DLL primitives, free-list toggling, epoch thresholds, low-degree settling,
  surrogate swaps, shrink-rebuild, `insertEdge`, `deleteEdge`, short-augmenting-path
  `(3/2)`-approximation theorem, and assembled `neimanSolomonImpl` / native result recoding /
  amortized operation-sequence bound / worst-case query certificates.

## References

* [E. W. Dijkstra, *A note on two problems in connexion with graphs*][Dijkstra1959]
* [Y. Shiloach and S. Even, *An On-Line Edge-Deletion Problem*][EvenShiloach1981]
* [M. L. Fredman and R. E. Tarjan, *Fibonacci heaps and their uses in improved network
  optimization algorithms*][FredmanTarjan1987]
* [J. E. Hopcroft and R. M. Karp, *An `n^{5/2}` Algorithm for Maximum Matchings in Bipartite
  Graphs*][HopcroftKarp1973]
* [O. Neiman and S. Solomon, *Simple Deterministic Algorithms for Fully Dynamic Maximal
  Matching*][NeimanSolomon2016]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*][CLRS2009]
-/
