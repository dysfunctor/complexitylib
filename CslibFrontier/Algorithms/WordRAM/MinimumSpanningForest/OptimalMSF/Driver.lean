/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.DecisionTree.Canonical
public import CslibFrontier.Algorithms.WordRAM.Kruskal
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.Foundations.Data.Nat.IterLog
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DecisionTree.PrecompSearch
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.Driver
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.OptimalMSF.BaseOps
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.OptimalMSF.PartitionRound
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.NatLog
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.Linarith

/-!
# Pettie–Ramachandran Minimum Spanning Forest Driver for Word-Sized Natural Weights

A step towards, not, Theorem 5.8 of [PettieRamachandran2002] (Section 5.1, p. 27), which remains
open in #8624. This module assembles Pettie and Ramachandran's deterministic minimum spanning forest
algorithm as a Word-RAM program on word-sized natural weights, following Section 2.1 (p. 18),
Section 2.3 (pp. 19–20), Section 3.2 (pp. 21–22), Section 4.1 (p. 23), Section 5 (pp. 23–24), and
Section 5.1 (pp. 25–27).

Theorem 5.8 bounds the running time of a comparison-based algorithm (Section 1, p. 17). The theorems
here assert only that some `Program .standard` meets the bound, and such a program may compute on
the weights. The bound `O(optDepthMN m n + 1)` then says nothing about optimality: for
`m ≤ n.choose 2` it is equivalent to `O(m + 1)`, by `le_two_mul_optDepthMN` and
`exists_optDepthMN_le_linear` (proved downstream), so any linear-time algorithm for word-sized
integer weights would also prove it.

Given an `n`-vertex, `m`-edge weighted undirected multigraph in standard `Kruskal.encode` layout
`[n, m, u₀, v₀, w₀, ...]`, `optimalMSFProg` proceeds as follows:

1. Handles `m = 0` directly via `emitMSFEdges`.
2. Runs `initPreprocessProg` to index raw edges, eliminate self-loops and parallel heavier edges,
   and compact isolated vertices (`n₀ ≤ 2 * m₀`).
3. Computes `r0 = Nat.iterLog 3 n₀` using `iterLogProg 3` (`memoryCost = 0`).
4. For small instances (`r0 < 24`), solves the preprocessed graph via Fredman–Tarjan
   (`denseCaseProg`) and lifts selected original MSF edges back to `Kruskal.encodeEdges`.
5. For large instances (`24 ≤ r0`), builds the canonical decision-tree table via `precomputeDTProg`,
   executes Borůvka–partition rounds (`boundedWhile` over `pr02LoopBodyProg` certified via
   `boundedWhile_potential_spec`), and finishes any remaining dense/small graph via `denseCaseProg`
   before emitting `Kruskal.encodeEdges`.

`realizes_optimalMSFProg` and `optimalMSF_wordRAM_spec` compile `optimalMSFProg` into a fixed,
width-blind (`¬prog.ReadsWidth`), random-free (`prog.IsRandFree`) `Program .standard` executing in
`O(optDepthMN m n + m + n + 1)` instructions (`ExecutesList`) on raw multigraphs (where
`optDepthMN` over simple graphs saturates once `m > n.choose 2`, and isolated vertices separately
account for the vertex overhead), while `optimalMSF_simpleGraph_isMST_spec` gives
`O(optDepthMN m n + 1)` instructions on connected simple graphs, certifying both
`IsMinSpanningForest (graphEdges G wt) msfEs` and `SimpleGraph.IsMST`.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.optimalMSFWordBound`: polynomial workspace
  value threshold using `Nat.iterLog 3` (logarithmic word width suffices for this threshold,
  with an additional `Fits w` condition for edge weights; any larger width `w` is allowed).
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.OptimalMSFArgs`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encOptimalMSFArgs`: 2-word input descriptor
  `[numVertices, numEdges]` matching words `0, 1` of `Kruskal.encode`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.optimalMSFProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.optimalMSFSafe`: top-level Word-RAM MSF program
  over `Memory.Prog` and its native safety predicate.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_optimalMSFProg`: uniform
  `Realizes .exact` compilation certificate for `optimalMSFProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.optimalMSFProg_spec`: functional correctness and
  `O(optDepthMN m n + m + n + 1)` memory-cost bound for `optimalMSFProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.optimalMSF_wordRAM_spec`: width-blind,
  random-free `Program .standard` driver theorem executing in `O(optDepthMN m n + m + n + 1)`
  instructions (`ExecutesList`) on raw multigraphs with word-sized natural weights
  (`IsMinSpanningForest`, toward #8624).
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.isMST_toSimpleGraph_of_isMinSpanningForest`:
  bridge from `IsMinSpanningForest` to Mathlib `SimpleGraph.IsMST` on connected graphs.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.optimalMSF_simpleGraph_isMST_spec`: connected
  simple graphs with word-sized natural weights (`IsMinSpanningForest` and `SimpleGraph.IsMST`) in
  `O(optDepthMN m n + 1)` `Program .standard` instructions, toward #8624.

## References

* [PettieRamachandran2002]: Seth Pettie and Vijaya Ramachandran, "An Optimal Minimum Spanning
  Tree Algorithm", *JACM* 49(1), 2002, Section 2.1 (p. 18), Section 2.3 (pp. 19–20), Section 3.2
  (pp. 21–22), Section 4.1 (p. 23), Section 5 (pp. 23–24), and Section 5.1 (pp. 25–27).
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.WordRAM.Kruskal
open Cslib.Query.MinimumSpanningForest
open Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase

/-! ## Section 1: Public Word-Width Bound and Input Record -/

/-- Polynomial workspace value threshold for `optimalMSFProg` on `n` vertices and `m` edges:
`10000 * m + 60000 * n + 2 * m * max 1 (Nat.iterLog 3 n) + 200000`. Logarithmic word width
`w = O(log (m * max 1 (Nat.iterLog 3 n) + n + 1))` suffices to satisfy
`Fits w (optimalMSFWordBound n m)` (with an additional `∀ e ∈ es, Fits w e.weight` condition
for edge weights), and the driver theorems allow any larger word width `w`. -/
@[expose] def optimalMSFWordBound (n m : ℕ) : ℕ :=
  10000 * m + 60000 * n + 2 * m * max 1 (Nat.iterLog 3 n) + 200000

/-- Public argument record `[numVertices, numEdges]` for `optimalMSFProg`, matching words `0` and
`1` of `Kruskal.encode`. -/
structure OptimalMSFArgs where
  /-- Number of input vertices `n`. -/
  numVertices : ℕ
  /-- Number of stride-3 raw input edges `m`. -/
  numEdges : ℕ
  deriving DecidableEq

/-- Faithful 2-word encoding of `OptimalMSFArgs` as `[numVertices, numEdges]`. -/
word_enc_structure encOptimalMSFArgs : OptimalMSFArgs where
  numVertices : wordWords,
  numEdges : wordWords

/-- Registered `WordEncoding` instance for `OptimalMSFArgs`. -/
instance : WordEncoding OptimalMSFArgs := ⟨2, encOptimalMSFArgs⟩

/-! ## Section 2: Private Subroutines, Argument Records, and Safety Helpers -/

private theorem optimalMSFWordBound_ge (n m : ℕ) :
    10000 * m + 60000 * n + 200000 ≤ optimalMSFWordBound n m := by
  unfold optimalMSFWordBound; omega

private structure OptimalMSFFinishArgs where
  selBuf : ℕ
  numVerts : ℕ
  numEdges : ℕ
  edgeBase : ℕ
  selLen : ℕ
  deriving DecidableEq

private word_enc_structure encOptimalMSFFinishArgs : OptimalMSFFinishArgs where
  selBuf : wordWords,
  numVerts : wordWords,
  numEdges : wordWords,
  edgeBase : wordWords,
  selLen : wordWords

private instance : WordEncoding OptimalMSFFinishArgs := ⟨5, encOptimalMSFFinishArgs⟩

private structure OptimalMSFBranchArgs where
  origNumEdges : ℕ
  numVerts : ℕ
  numEdges : ℕ
  edgeBase : ℕ
  deriving DecidableEq

private word_enc_structure encOptimalMSFBranchArgs : OptimalMSFBranchArgs where
  origNumEdges : wordWords,
  numVerts : wordWords,
  numEdges : wordWords,
  edgeBase : wordWords

private instance : WordEncoding OptimalMSFBranchArgs := ⟨4, encOptimalMSFBranchArgs⟩

private structure OptimalMSFBranchBArgs where
  origNumEdges : ℕ
  numVerts : ℕ
  numEdges : ℕ
  edgeBase : ℕ
  r0 : ℕ
  deriving DecidableEq

private word_enc_structure encOptimalMSFBranchBArgs : OptimalMSFBranchBArgs where
  origNumEdges : wordWords,
  numVerts : wordWords,
  numEdges : wordWords,
  edgeBase : wordWords,
  r0 : wordWords

private instance : WordEncoding OptimalMSFBranchBArgs := ⟨5, encOptimalMSFBranchBArgs⟩

private def emitMSFEdgesSafe (w : ℕ) (d : SelectedEdgesArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ d.selBase + d.count ≤ s.frontier ∧
  Fits w (s.frontier + (3 * d.count + 1)) ∧
  ∀ j < d.count, d.srcBase + 3 * s.mem (d.selBase + j) + 3 ≤ s.frontier

private theorem realizes_emitMSFEdges' :
    Realizes .exact emitMSFEdges WordEncoding.encode WordEncoding.encode
      emitMSFEdgesSafe (fun _ _ => 0) :=
  realizes_emitMSFEdges

private def denseCaseSafe (w : ℕ) (g : GraphSlice) (s : Memory.State) : Prop :=
  Fits w 16 ∧ g.edgeBase + 4 * g.numEdges ≤ s.frontier ∧
  Fits w (s.frontier + (21 * g.numEdges + 8 * g.numVertices +
    76 * g.numEdges * Nat.iterClogBeta ((2 * g.numEdges) / g.numVertices) g.numVertices + 3)) ∧
  ∀ j < g.numEdges,
    s.mem (g.edgeBase + 4 * j) < g.numVertices ∧
    s.mem (g.edgeBase + 4 * j + 1) < g.numVertices

private theorem realizes_denseCaseProg' :
    Realizes .exact denseCaseProg WordEncoding.encode WordEncoding.encode
      denseCaseSafe (fun _ _ => 0) :=
  realizes_denseCaseProg

private theorem edgePartitionFrom_eq_of_all_self {n : ℕ} {W : Type}
    (p : DisjointSet.Partition n) (es : List (WeightedEdge n W))
    (hself : ∀ e ∈ es, e.u = e.v) :
    edgePartitionFrom p es = p := by
  induction es generalizing p with
  | nil => rfl
  | cons e rest ih =>
    rw [edgePartitionFrom_cons, hself e List.mem_cons_self, DisjointSet.Partition.merge_self]
    exact ih p (fun f hf => hself f (List.mem_cons_of_mem _ hf))

private theorem isMinSpanningForest_nil_of_all_self {n : ℕ} (es : List (WeightedEdge n ℕ))
    (hself : ∀ e ∈ es, e.u = e.v) : IsMinSpanningForest es [] := by
  refine ⟨⟨List.nil_subperm, isAcyclic_nil, ?_⟩, fun _ _ => Nat.zero_le _⟩
  rw [edgePartition, edgePartition, edgePartitionFrom_nil,
    edgePartitionFrom_eq_of_all_self _ es hself]

private theorem realizes_consequence_of {B : Basis} {α δ : Type} {k l : ℕ}
    {p : δ → Memory.Prog α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe safe' : ℕ → δ → Memory.State → Prop} {work work' : δ → Memory.State → ℕ}
    (h : Realizes B p input output safe work)
    (hsafe : ∀ w d s, (∀ i, Fits w (input d i)) → Memory.WellFormed w s →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p d)) →
      safe' w d s → safe w d s)
    (hwork : ∀ w d s, (∀ i, Fits w (input d i)) → Memory.WellFormed w s →
      safe' w d s → work d s ≤ work' d s) :
    Realizes B p input output safe' work' := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨n, C, emit, he.consequence_of hsafe fun hwords hmem _ hs' hy => ?_⟩
  exact hy.mono (Nat.mul_le_mul_left C (by have := hwork _ _ _ hwords hmem hs'; omega))

/-- The postcondition of a driver stage: `outBase` holds `Kruskal.encodeEdges` of a minimum
spanning forest of `es` with at most `es.length` edges. -/
private def MSFEmitted (w : ℕ) {n : ℕ} (es : List (WeightedEdge n ℕ)) (outBase : ℕ)
    (s' : Memory.State) : Prop :=
  ∃ msfEs : List (WeightedEdge n ℕ), IsMinSpanningForest es msfEs ∧ msfEs.length ≤ es.length ∧
    outputList s'.mem outBase = Kruskal.encodeEdges msfEs ∧ Fits w (outBase + 3 * msfEs.length)

/-- The specification form of the driver stages, read as a framed triple over all of memory
whose postcondition is `MSFEmitted`, so that stages compose by the framed-triple call rules. -/
private theorem msfStage_iff {w c n : ℕ} {es : List (WeightedEdge n ℕ)} {s : Memory.State}
    {p : Memory.Prog ℕ} {P : Prop} :
    (P ∧ (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      ∃ msfEs : List (WeightedEdge n ℕ), IsMinSpanningForest es msfEs ∧
        msfEs.length ≤ es.length ∧
        outputList ((Memory.spec 0).clientState s p).mem ((Memory.spec 0).clientResult s p) =
          Kruskal.encodeEdges msfEs ∧
        Fits w ((Memory.spec 0).clientResult s p + 3 * msfEs.length) ∧ memoryCost p s ≤ c) ↔
    P ∧ Memory.FramedTriple w s p c Set.univ (MSFEmitted w es) := by
  refine ⟨fun ⟨hP, hv, msfEs, h1, h2, h3, h4, hc⟩ => ⟨hP, framedTriple_iff_realization.mpr
    ⟨hv, hc, ⟨Memory.frontier_le_clientState (w := 0) s p, fun _ _ h => (h trivial).elim⟩,
      msfEs, h1, h2, h3, h4⟩⟩, fun ⟨hP, h⟩ => ?_⟩
  obtain ⟨hv, hc, -, msfEs, h1, h2, h3, h4⟩ := framedTriple_iff_realization.mp h
  exact ⟨hP, hv, msfEs, h1, h2, h3, h4, hc⟩

private theorem emitEmptyMSF_spec {w n : ℕ} {es : List (WeightedEdge n ℕ)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hraw : HoldsEdges 3 es s.mem) (hraw_fr : 3 + 3 * es.length ≤ s.frontier)
    (hself : ∀ e ∈ es, e.u = e.v) (hfit : Fits w (s.frontier + 1)) :
    emitMSFEdgesSafe w ⟨3, 0, 0⟩ s ∧
    Memory.FramedTriple w s (emitMSFEdges ⟨3, 0, 0⟩) 4 Set.univ (MSFEmitted w es) := by
  have hemit := emitMSFEdges_spec (es := es) (d := ⟨3, 0, 0⟩) (selIds := []) h16 hwf hraw
    (by dsimp only; omega) (fun j hj => absurd hj (Nat.not_lt_zero _)) (by dsimp only; omega)
    rfl (by dsimp only; simpa using hfit)
  dsimp only at hemit
  refine ⟨⟨h16, by dsimp only; omega, by dsimp only; simpa using hfit,
    fun j hj => absurd hj (Nat.not_lt_zero _)⟩, ?_⟩
  exact (hemit.frame_mono (Set.subset_univ _)).mono (by simp) fun _ _ ⟨hout, _, _, hlist⟩ =>
    ⟨[], isMinSpanningForest_nil_of_all_self es hself, Nat.zero_le _,
      by simpa using hlist, by rw [hout, List.length_nil]; fits⟩

private theorem realizes_iterLog3 : Realizes .exact
    (fun x : ℕ => iterLogProg 3 x) WordEncoding.encode WordEncoding.encode
    (fun w _ _ => Fits w 3) (fun x _ => 3 * (Nat.log 2 x + 3)) := by
  have hraw : Realizes .exact (fun x : ℕ => (fun p : ℕ × ℕ => iterLogProg p.1 p.2) (3, x))
      WordEncoding.encode WordEncoding.encode
      (fun w _ _ => Fits w 3) (fun x _ => 3 * (Nat.log 2 x + 3)) := by
    realize [realizes_iterLogProg]
    all_goals fits
  exact hraw

/-! ## Section 3: Private Finish Stage (`optimalMSFFinishProg`) -/

private def optimalMSFFinishProg (a : OptimalMSFFinishArgs) : Memory.Prog ℕ :=
  if a.numEdges = 0 then emitMSFEdges ⟨3, a.selBuf, a.selLen⟩
  else do
    let dc ← denseCaseProg ⟨a.numVerts, a.numEdges, a.edgeBase⟩
    let tot ← appendSelIdsProg ⟨dc.edgeBase, a.selBuf, a.selLen, dc.numEdges⟩
    emitMSFEdges ⟨3, a.selBuf, tot⟩

private def optimalMSFFinishProgSafe (w : ℕ) (a : OptimalMSFFinishArgs)
    (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (a.selLen + 1) ∧
  (a.numEdges = 0 → emitMSFEdgesSafe w ⟨3, a.selBuf, a.selLen⟩ s) ∧
  (a.numEdges ≠ 0 →
    denseCaseSafe w ⟨a.numVerts, a.numEdges, a.edgeBase⟩ s ∧
    let dc := (Memory.spec 0).clientResult s (denseCaseProg ⟨a.numVerts, a.numEdges, a.edgeBase⟩)
    let s₁ := (Memory.spec 0).clientState s (denseCaseProg ⟨a.numVerts, a.numEdges, a.edgeBase⟩)
    appendSelIdsProgSafe w ⟨dc.edgeBase, a.selBuf, a.selLen, dc.numEdges⟩ s₁ ∧
    let tot := (Memory.spec 0).clientResult s₁
      (appendSelIdsProg ⟨dc.edgeBase, a.selBuf, a.selLen, dc.numEdges⟩)
    let s₂ := (Memory.spec 0).clientState s₁
      (appendSelIdsProg ⟨dc.edgeBase, a.selBuf, a.selLen, dc.numEdges⟩)
    emitMSFEdgesSafe w ⟨3, a.selBuf, tot⟩ s₂)

private theorem realizes_optimalMSFFinishProg : Realizes .exact
    optimalMSFFinishProg WordEncoding.encode WordEncoding.encode
    optimalMSFFinishProgSafe (fun _ _ => 0) := by
  unfold optimalMSFFinishProg
  realize [realizes_emitMSFEdges', realizes_denseCaseProg', realizes_appendSelIdsProg]
  all_goals first
    | exact h.2.2.1 (by assumption)
    | exact h.2.2.2 (by assumption) |>.1
    | exact h.2.2.2 (by assumption) |>.2.1
    | exact h.2.2.2 (by assumption) |>.2.2
    | (have h16 := h.1; fits)

private theorem optimalMSFFinishProg_spec {w nOrig nEnd betaBound selBuf ebEnd selLen : ℕ}
    {es : List (WeightedEdge nOrig ℕ)} {accIds : List (Fin es.length)}
    {esEnd : List (IndexedEdge nEnd)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hbeta_le : esEnd.length * Nat.iterClogBeta ((2 * esEnd.length) / nEnd) nEnd ≤ betaBound)
    (hraw : HoldsEdges 3 es s.mem)
    (hraw_sel : 3 + 3 * es.length ≤ selBuf)
    (hsel_fr : selBuf + es.length ≤ s.frontier)
    (hacc_len : accIds.length = selLen)
    (hacc_mem : ∀ j (hj : j < accIds.length), s.mem (selBuf + j) = accIds[j].val)
    (hes_holds : HoldsIndexedEdges ebEnd esEnd s.mem)
    (hes_fr : ebEnd + 4 * esEnd.length ≤ s.frontier)
    (hinv : MSFLiftInv es accIds esEnd)
    (hfit : Fits w (s.frontier + 21 * esEnd.length + 8 * nEnd + 76 * betaBound +
      3 * es.length + 4)) :
    let st : OptimalMSFFinishArgs := ⟨selBuf, nEnd, esEnd.length, ebEnd, selLen⟩
    optimalMSFFinishProgSafe w st s ∧
    Memory.FramedTriple w s (optimalMSFFinishProg st)
      (889 * betaBound + 64 * esEnd.length + 8 * es.length + 18 * nEnd + 15) Set.univ
      (MSFEmitted w es) := by
  have hsum_le := hinv.sum_le
  have hfit_sel1 : Fits w (selLen + 1) := by fits
  by_cases hm0 : esEnd.length = 0
  · -- No edge remains: the accumulated identifiers already select the whole forest.
    obtain ⟨remIds, hrem_val, hrem_msf⟩ := hinv.2.2.2.2 [] List.nil_subperm (by
      rw [List.eq_nil_of_length_eq_zero hm0]
      exact ⟨⟨List.nil_subperm, isAcyclic_nil, rfl⟩, fun _ _ => Nat.zero_le _⟩)
    obtain rfl : remIds = [] := by simpa using hrem_val
    simp only [List.append_nil] at hrem_msf
    have hfit_emit : Fits w (s.frontier + (3 * selLen + 1)) := by fits
    have hemit := emitMSFEdges_spec (es := es) (d := ⟨3, selBuf, selLen⟩) h16 hwf hraw
      (by dsimp only; omega) hacc_mem (by dsimp only; omega) hacc_len.symm hfit_emit
    dsimp only at hemit
    refine ⟨⟨h16, hfit_sel1, fun _ => ⟨h16, by dsimp only; omega, hfit_emit, fun j hj => ?_⟩,
      fun h => absurd hm0 h⟩, ?_⟩
    · dsimp only at hj ⊢; rw [hacc_mem j (by omega)]; have := (accIds[j]'(by omega)).isLt; omega
    simp only [optimalMSFFinishProg, hm0, ↓reduceIte]
    exact (hemit.frame_mono (Set.subset_univ _)).mono (by omega) fun _ _ ⟨hout, _, _, hlist⟩ =>
      ⟨_, hrem_msf, by simp only [List.length_map]; omega, hlist,
        by rw [hout, List.length_map]; fits⟩
  · -- Stage 1: Fredman–Tarjan solves the remaining graph.
    have hfit_dc : Fits w (s.frontier + (21 * esEnd.length + 8 * nEnd +
        76 * esEnd.length * Nat.iterClogBeta ((2 * esEnd.length) / nEnd) nEnd + 3)) := by
      rw [Nat.mul_assoc 76]
      fits
    obtain ⟨dc, s₁, h_dc, h_s1, h1, hmod1, -, hdc1_ge_s, hdc_fr, hs1_fr, hwf1, msfSub, hmsf_len,
      hmsf_holds, hmsf_sub, hmsf_msf⟩ :=
      (denseCaseProg_spec h16 hwf hes_holds hes_fr hfit_dc).exists_eq
    rw [Nat.mul_assoc 76] at hs1_fr
    obtain ⟨remIds, hrem_val, hrem_msf⟩ := hinv.2.2.2.2 msfSub hmsf_sub hmsf_msf
    have hrem_len : remIds.length = dc.numEdges := by
      simpa [hmsf_len] using congrArg List.length hrem_val
    have hmsf_le : msfSub.length ≤ esEnd.length := hmsf_sub.length_le
    have htot_le : accIds.length + remIds.length ≤ es.length := by omega
    have hs_le_s1 := hmod1.1
    -- Stage 2: the identifiers of the forest's edges follow the accumulated ones.
    obtain ⟨tot, s₂, h_tot, h_s2, h2, hmod2, htot_eq, hs2_fr, hwf2, hset2⟩ :=
      (appendSelIdsProg_spec (dstBase := selBuf) (dstOff := selLen) h16 hwf1 hmsf_holds
        (by omega) (by omega) (Or.inr (by omega))).exists_eq
    rw [hmsf_len] at h2 h_s2 h_tot
    let allIds : List (Fin es.length) := accIds ++ remIds
    have hall_len : allIds.length = tot := by
      dsimp only [allIds]; rw [List.length_append, hacc_len, hrem_len, htot_eq, hmsf_len]
    have hall_mem : ∀ j (hj : j < allIds.length), s₂.mem (selBuf + j) = allIds[j].val :=
      selBuf_holds_append
        (fun j hj1 =>
          (hmod2.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega)).trans
            ((hmod1.mem_eq_of_not_mem (by omega) (Set.notMem_empty _)).trans (hacc_mem j hj1)))
        fun j hj2 => by
          have hget := List.getElem_of_eq hrem_val
            (show j < (remIds.map Fin.val).length by simp [hj2])
          simp only [List.getElem_map] at hget
          rw [hacc_len, hset2 j (by omega), hget]
    have hraw2 : HoldsEdges 3 es s₂.mem := holdsEdges_frame hraw fun a _ _ =>
      (hmod2.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega)).trans
        (hmod1.mem_eq_of_not_mem (by omega) (Set.notMem_empty a))
    have hfit_emit : Fits w (s₂.frontier + (3 * tot + 1)) := by fits
    -- Stage 3: the selected original edges are emitted.
    have h3 := emitMSFEdges_spec (es := es) (d := ⟨3, selBuf, tot⟩) h16 hwf2 hraw2
      (by dsimp only; omega) hall_mem (by dsimp only; omega) hall_len.symm hfit_emit
    dsimp only at h3
    refine ⟨⟨h16, hfit_sel1, fun h => absurd h hm0, fun _ => ?_⟩, ?_⟩
    · dsimp only
      rw [h_dc, h_s1]
      refine ⟨⟨h16, hes_fr, hfit_dc, hes_holds.endpoints_lt⟩,
        ⟨h16, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
      rw [h_tot, h_s2]
      refine ⟨h16, by dsimp only; omega, hfit_emit, fun j hj => ?_⟩
      dsimp only at hj ⊢; rw [hall_mem j (by omega)]; have := (allIds[j]'(by omega)).isLt; omega
    simp only [optimalMSFFinishProg, hm0, ↓reduceIte]
    exact (FramedTriple.call_eq h1 (Set.subset_univ _) <|
      FramedTriple.call_eq h2 (Set.subset_univ _) <|
      (h3.frame_mono (Set.subset_univ _)).mono le_rfl fun _ _ ⟨hout, _, _, hlist⟩ =>
        ⟨allIds.map fun i => es[i.val], hrem_msf, by simp [allIds, htot_le], hlist,
          by rw [hout, List.length_map]; fits⟩).mono
      (by rw [Nat.mul_assoc 889]; omega) fun _ _ => id

/-! ## Section 4: Private Small-Vertex (`optimalMSFBranchA`) & Large-Vertex (`optimalMSFBranchB`) -/

private def optimalMSFBranchA (a : OptimalMSFBranchArgs) : Memory.Prog ℕ := do
  let selBuf ← Memory.allocDirty a.origNumEdges
  optimalMSFFinishProg ⟨selBuf, a.numVerts, a.numEdges, a.edgeBase, 0⟩

private def optimalMSFBranchASafe (w : ℕ) (a : OptimalMSFBranchArgs)
    (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w a.origNumEdges ∧ Fits w (s.frontier + a.origNumEdges) ∧
  optimalMSFFinishProgSafe w ⟨s.frontier, a.numVerts, a.numEdges, a.edgeBase, 0⟩
    ⟨s.mem, s.frontier + a.origNumEdges⟩

private theorem realizes_optimalMSFBranchA : Realizes .exact
    optimalMSFBranchA WordEncoding.encode WordEncoding.encode
    optimalMSFBranchASafe (fun _ _ => 0) := by
  unfold optimalMSFBranchA
  realize [realizes_optimalMSFFinishProg]
  exact h.2.2.2

private theorem optimalMSFBranchA_spec {w nOrig n₀ edgeBase₀ : ℕ}
    {es : List (WeightedEdge nOrig ℕ)} {es₀ : List (IndexedEdge n₀)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hn₀_le : n₀ ≤ nOrig) (hm₀_le : es₀.length ≤ es.length)
    (hr0_lt : Nat.iterLog 3 n₀ < 24)
    (hraw : HoldsEdges 3 es s.mem) (hraw_fr : 3 + 3 * es.length ≤ s.frontier)
    (hes0_holds : HoldsIndexedEdges edgeBase₀ es₀ s.mem)
    (hes0_fr : edgeBase₀ + 4 * es₀.length ≤ s.frontier)
    (hinv0 : MSFLiftInv es [] es₀)
    (hfit : Fits w (s.frontier + 329 * es.length + 34968 * nOrig + 4)) :
    let a : OptimalMSFBranchArgs := ⟨es.length, n₀, es₀.length, edgeBase₀⟩
    optimalMSFBranchASafe w a s ∧
    Memory.FramedTriple w s (optimalMSFBranchA a)
      (3628 * es.length + 408958 * nOrig + 16) Set.univ (MSFEmitted w es) := by
  have hlog_le23 : Nat.iterLog 3 n₀ ≤ 23 := by omega
  have hbeta : es₀.length * Nat.iterClogBeta ((2 * es₀.length) / n₀) n₀ ≤
      4 * es₀.length + 460 * n₀ := by
    have h := Nat.mul_iterClogBeta_div_le_iterLog (by decide : 1 ≤ 3) es₀.length n₀
    simp only [Nat.reduceAdd, Nat.reduceMul, Nat.mul_assoc] at h
    stride_omega [show 460 * n₀ = 20 * (n₀ * 23) by omega]
  have hfit_alloc : Fits w (s.frontier + es.length) := by fits
  let s₁ : Memory.State := ⟨s.mem, s.frontier + es.length⟩
  obtain ⟨hsafe_fin, hfin⟩ := optimalMSFFinishProg_spec (s := s₁) (selBuf := s.frontier)
    (selLen := 0) (accIds := []) h16 ⟨hfit_alloc, hwf.mem_fits⟩ hbeta hraw hraw_fr
    le_rfl rfl (fun j hj => absurd hj (Nat.not_lt_zero _)) hes0_holds (by dsimp only [s₁]; omega)
    hinv0 (by dsimp only [s₁]; fits)
  refine ⟨⟨h16, by fits, hfit_alloc, hsafe_fin⟩, ?_⟩
  unfold optimalMSFBranchA
  exact (FramedTriple.allocDirty_bind hfit_alloc hfin).mono (by omega) fun _ _ => id

private def optimalMSFBranchB (a : OptimalMSFBranchBArgs) : Memory.Prog ℕ := do
  let tableBase ← precomputeDTProg a.r0
  let selBuf ← Memory.allocDirty a.origNumEdges
  let stFin ← boundedWhile (fun (_ : PR02LoopEnv) (st : PR02LoopState) => 0 < st.cont)
    pr02LoopBodyProg ⟨a.r0, tableBase, selBuf⟩ (a.origNumEdges + 1)
    ⟨1, a.numVerts, a.numEdges, a.edgeBase, 0⟩
  optimalMSFFinishProg ⟨selBuf, stFin.numVerts, stFin.numEdges, stFin.edgeBase, stFin.selLen⟩

private def optimalMSFBranchBSafe (w : ℕ) (a : OptimalMSFBranchBArgs)
    (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w a.origNumEdges ∧ Fits w a.r0 ∧ Fits w a.numVerts ∧ Fits w a.numEdges ∧
  Fits w a.edgeBase ∧
  precomputeDTProgSafe w a.r0 s ∧
  let tableBase := (Memory.spec 0).clientResult s (precomputeDTProg a.r0)
  let s₁ := (Memory.spec 0).clientState s (precomputeDTProg a.r0)
  Fits w (s₁.frontier + a.origNumEdges) ∧
  let env : PR02LoopEnv := ⟨a.r0, tableBase, s₁.frontier⟩
  let s₂ : Memory.State := ⟨s₁.mem, s₁.frontier + a.origNumEdges⟩
  let st₀ : PR02LoopState := ⟨1, a.numVerts, a.numEdges, a.edgeBase, 0⟩
  whileSafe (fun (_ : PR02LoopEnv) (st : PR02LoopState) => 0 < st.cont)
    pr02LoopBodyProg pr02LoopBodyProgSafe w env (a.origNumEdges + 1) st₀ s₂ ∧
  let stFin := (Memory.spec 0).clientResult s₂
    (boundedWhile (fun (_ : PR02LoopEnv) (st : PR02LoopState) => 0 < st.cont)
      pr02LoopBodyProg env (a.origNumEdges + 1) st₀)
  let s₃ := (Memory.spec 0).clientState s₂
    (boundedWhile (fun (_ : PR02LoopEnv) (st : PR02LoopState) => 0 < st.cont)
      pr02LoopBodyProg env (a.origNumEdges + 1) st₀)
  optimalMSFFinishProgSafe w
    ⟨s₁.frontier, stFin.numVerts, stFin.numEdges, stFin.edgeBase, stFin.selLen⟩ s₃

private theorem realizes_optimalMSFBranchB : Realizes .exact
    optimalMSFBranchB WordEncoding.encode WordEncoding.encode
    optimalMSFBranchBSafe (fun a _ => a.origNumEdges + 1) := by
  have hraw : Realizes .exact optimalMSFBranchB WordEncoding.encode WordEncoding.encode
      optimalMSFBranchBSafe
      (fun a s =>
        let tableBase := (Memory.spec 0).clientResult s (precomputeDTProg a.r0)
        let s₁ := (Memory.spec 0).clientState s (precomputeDTProg a.r0)
        let env : PR02LoopEnv := ⟨a.r0, tableBase, s₁.frontier⟩
        let s₂ : Memory.State := ⟨s₁.mem, s₁.frontier + a.origNumEdges⟩
        let st₀ : PR02LoopState := ⟨1, a.numVerts, a.numEdges, a.edgeBase, 0⟩
        whileWork (fun (_ : PR02LoopEnv) (st : PR02LoopState) => 0 < st.cont)
          pr02LoopBodyProg (fun _ _ => 0) env (a.origNumEdges + 1) st₀ s₂) := by
    unfold optimalMSFBranchB
    realize [realizes_precomputeDTProg, realizes_pr02LoopBodyProg, realizes_optimalMSFFinishProg]
    · exact h.2.2.2.2.2.2.1
    · rcases h with ⟨h16, h1, h2, h3, h4, h5, -, h6, -⟩
      fits
    · exact fun _ => h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2
  refine hraw.consequence (fun _ _ _ _ _ h => h) fun a s => ?_
  simpa only [Nat.zero_add, Nat.mul_one] using
    whileWork_le _ _ (K := 0) (fun _ _ => le_rfl) _ (a.origNumEdges + 1) _ _

private theorem optimalMSFBranchB_spec {w nOrig n₀ edgeBase₀ : ℕ}
    {es : List (WeightedEdge nOrig ℕ)} {es₀ : List (IndexedEdge n₀)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hn₀_le : n₀ ≤ nOrig) (hn₀_le_2m : n₀ ≤ 2 * es₀.length)
    (hm₀_le : es₀.length ≤ es.length) (hr0_ge : 24 ≤ Nat.iterLog 3 n₀)
    (hraw : HoldsEdges 3 es s.mem) (hraw_fr : 3 + 3 * es.length ≤ s.frontier)
    (hes0_holds : HoldsIndexedEdges edgeBase₀ es₀ s.mem)
    (hes0_fr : edgeBase₀ + 4 * es₀.length ≤ s.frontier)
    (hinv0 : MSFLiftInv es [] es₀)
    (hfit : Fits w (s.frontier + 4570 * es.length + 760 * nOrig +
      2 * es.length * max 1 (Nat.iterLog 3 nOrig) + 97400)) :
    let r0 := Nat.iterLog 3 n₀
    let a : OptimalMSFBranchBArgs := ⟨es.length, n₀, es₀.length, edgeBase₀, r0⟩
    optimalMSFBranchBSafe w a s ∧
    Memory.FramedTriple w s (optimalMSFBranchB a)
      (30 * optDepthMN es.length nOrig + 59200 * es.length + 5020 * nOrig + 1138055) Set.univ
      (MSFEmitted w es) := by
  set r0 := Nat.iterLog 3 n₀
  have hdt_le : dtPrecompCost r0 ≤ n₀ := dtPrecompCost_iterLog_le_of_ge_24 hr0_ge
  have hr0_le_n0 : r0 ≤ n₀ := Nat.iterLog_le_self 3 n₀
  have hr0_log : max 1 (Nat.iterLog 3 n₀) ≤ r0 := by omega
  have hmul_r0 : 2 * es₀.length * r0 ≤ 2 * es.length * max 1 (Nat.iterLog 3 nOrig) := by
    gcongr; exact le_max_of_le_right (Nat.iterLog_mono 3 hn₀_le)
  have hfit_dt : Fits w (s.frontier + dtPrecompCost r0) := by fits
  -- Stage 1: the canonical decision-tree table.
  obtain ⟨tableBase, s₁, h_tb, h_s1, h1, hmod1, hwf1, hs1_fr, htab1, htib1⟩ :=
    (precomputeDTProg_spec hwf ((precomputeDTProgSafe_iff w r0 s).mpr hfit_dt)).exists_eq
  have hs_le_s1 := hmod1.1
  have hfit_alloc : Fits w (s₁.frontier + es.length) := by fits
  -- Stage 2 & 3: the selected-edge buffer and Borůvka–partition rounds.
  let fBudget := s.frontier + n₀ + es.length + 1200 * es₀.length + 750 * n₀ +
    2 * es₀.length * r0 + 100
  obtain ⟨hsafe_loop, hloop_ft⟩ := pr02OuterLoop_spec (fBudget := fBudget) hwf1 hn₀_le_2m
    hm₀_le hr0_ge hr0_log htab1 htib1
    (hes0_holds.congr fun x _ hx =>
      hmod1.mem_eq_of_not_mem (hx.trans_le hes0_fr) (Set.notMem_empty x))
    (hes0_fr.trans hs_le_s1) hinv0 (by dsimp only [fBudget]; omega)
    (by dsimp only [fBudget]; fits)
  obtain ⟨stFin, s₃, h_stFin, h_s3, hloop, -, hst_exit, hnFin_le, hmFin_le, hebFin_fr,
    hwf3, hmod3, hfr_s3, accFin, esFin, hesFin_len, hesFin_holds, haccFin_len, haccFin_mem,
    hinvFin⟩ := hloop_ft.exists_eq
  -- Stage 4: the dense-case finish and the emission of the selected original edges.
  have hbeta_fin : esFin.length * Nat.iterClogBeta ((2 * esFin.length) / stFin.numVerts)
      stFin.numVerts ≤ 44 * esFin.length + 1280 := by
    have h := Nat.mul_iterClogBeta_div_le_iterLog (by decide : 1 ≤ 3) esFin.length stFin.numVerts
    simp only [Nat.reduceAdd, Nat.reduceMul, Nat.mul_assoc] at h
    rcases hesFin_len ▸ hst_exit with h0 | hn64 | hdense
    · simp [h0]
    · have hlog64 : Nat.iterLog 3 stFin.numVerts ≤ 1 :=
        (Nat.iterLog_mono 3 hn64).trans (by decide : Nat.iterLog 3 64 ≤ 1)
      rw [show max 1 (Nat.iterLog 3 stFin.numVerts) = 1 by omega, Nat.mul_one] at h
      omega
    · stride_omega [(max_le_max le_rfl (Nat.iterLog_mono 3 hnFin_le)).trans hr0_log]
  obtain ⟨hsafe_fin, hfin⟩ := optimalMSFFinishProg_spec h16 hwf3 hbeta_fin
    (holdsEdges_frame hraw fun x _ _ =>
      (hmod3.mem_eq_of_not_mem (by dsimp only; omega) (by simp only [Set.mem_Ico]; omega)).trans
        (hmod1.mem_eq_of_not_mem (by omega) (Set.notMem_empty x)))
    (by omega) hmod3.1 haccFin_len haccFin_mem hesFin_holds (hesFin_len ▸ hebFin_fr) hinvFin
    (by dsimp only [fBudget] at hfr_s3; fits)
  rw [hesFin_len] at hsafe_fin hfin
  have hopt_le : optDepthMN es₀.length n₀ ≤ optDepthMN es.length nOrig :=
    (optDepthMN_mono_m hm₀_le).trans (optDepthMN_mono_n hn₀_le)
  refine ⟨⟨h16, by fits, by fits, by fits, by fits, by fits,
    (precomputeDTProgSafe_iff w r0 s).mpr hfit_dt, ?_⟩, ?_⟩
  · dsimp only
    rw [h_tb, h_s1]
    exact ⟨hfit_alloc, hsafe_loop, by rw [h_stFin, h_s3]; exact hsafe_fin⟩
  · obtain ⟨resFin, s₄, -, -, hfin_eq, -, hfin_post⟩ := hfin.exists_eq
    clear hloop_ft hfin
    unfold optimalMSFBranchB
    framed_triple

/-! ## Section 5: Private Dispatch (`optimalMSFPositiveProg`, `optimalMSFNonEmptyProg`) -/

private def optimalMSFPositiveProg (a : OptimalMSFBranchArgs) : Memory.Prog ℕ := do
  let r0 ← iterLogProg 3 a.numVerts
  if r0 < 24 then optimalMSFBranchA a
  else optimalMSFBranchB ⟨a.origNumEdges, a.numVerts, a.numEdges, a.edgeBase, r0⟩

private def optimalMSFPositiveSafe (w : ℕ) (a : OptimalMSFBranchArgs)
    (s : Memory.State) : Prop :=
  Fits w 24 ∧
  let r0 := (Memory.spec 0).clientResult s (iterLogProg 3 a.numVerts)
  let s₁ := (Memory.spec 0).clientState s (iterLogProg 3 a.numVerts)
  (r0 < 24 → optimalMSFBranchASafe w a s₁) ∧
  (¬r0 < 24 → optimalMSFBranchBSafe w ⟨a.origNumEdges, a.numVerts, a.numEdges, a.edgeBase, r0⟩ s₁)

private theorem realizes_optimalMSFPositiveProg : Realizes .exact
    optimalMSFPositiveProg WordEncoding.encode WordEncoding.encode
    optimalMSFPositiveSafe
    (fun a _ => 3 * (Nat.log 2 a.numVerts + 3) + (a.origNumEdges + 1)) := by
  have hraw : Realizes .exact optimalMSFPositiveProg WordEncoding.encode WordEncoding.encode
      optimalMSFPositiveSafe
      (fun a s =>
        3 * (Nat.log 2 a.numVerts + 3) +
          if (Memory.spec 0).clientResult s (iterLogProg 3 a.numVerts) < 24 then 0
          else a.origNumEdges + 1) := by
    unfold optimalMSFPositiveProg
    realize [realizes_iterLog3, realizes_optimalMSFBranchA, realizes_optimalMSFBranchB]
    all_goals first
      | fits [h.1]
      | exact h.2.1 (by assumption)
      | exact h.2.2 (by assumption)
  refine hraw.consequence (fun _ _ _ _ _ h => h) fun a s => ?_
  split_ifs <;> omega

private def optimalMSFNonEmptyProg (a : OptimalMSFArgs) : Memory.Prog ℕ := do
  let pre ← initPreprocessProg ⟨a.numVertices, a.numEdges, 3⟩
  if pre.numEdges = 0 then emitMSFEdges ⟨3, 0, 0⟩
  else optimalMSFPositiveProg ⟨a.numEdges, pre.numVertices, pre.numEdges, pre.edgeBase⟩

private def optimalMSFNonEmptySafe (w : ℕ) (a : OptimalMSFArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧
  initPreprocessProgSafe w ⟨a.numVertices, a.numEdges, 3⟩ s ∧
  let pre := (Memory.spec 0).clientResult s (initPreprocessProg ⟨a.numVertices, a.numEdges, 3⟩)
  let s₁ := (Memory.spec 0).clientState s (initPreprocessProg ⟨a.numVertices, a.numEdges, 3⟩)
  (pre.numEdges = 0 → emitMSFEdgesSafe w ⟨3, 0, 0⟩ s₁) ∧
  (pre.numEdges ≠ 0 →
    optimalMSFPositiveSafe w ⟨a.numEdges, pre.numVertices, pre.numEdges, pre.edgeBase⟩ s₁)

private theorem realizes_optimalMSFNonEmptyProg : Realizes .exact
    optimalMSFNonEmptyProg WordEncoding.encode WordEncoding.encode
    optimalMSFNonEmptySafe
    (fun a _ => 3 * (Nat.log 2 a.numVertices + 3) + (a.numEdges + 1)) := by
  have hraw : Realizes .exact optimalMSFNonEmptyProg WordEncoding.encode WordEncoding.encode
      optimalMSFNonEmptySafe
      (fun a s =>
        let pre := (Memory.spec 0).clientResult s
          (initPreprocessProg ⟨a.numVertices, a.numEdges, 3⟩)
        if pre.numEdges = 0 then 0
        else 3 * (Nat.log 2 pre.numVertices + 3) + (a.numEdges + 1)) := by
    unfold optimalMSFNonEmptyProg
    realize [realizes_initPreprocessProg, realizes_emitMSFEdges', realizes_optimalMSFPositiveProg]
    · fits [h.1]
    · exact h.2.1
    · fits [h.1]
    · exact h.2.2.1 hc
    · exact h.2.2.2 hc
  refine realizes_consequence_of hraw (fun _ _ _ _ _ _ h => h) fun w a s _ hmem hsafe => ?_
  have hnv : ((Memory.spec 0).clientResult s
      (initPreprocessProg ⟨a.numVertices, a.numEdges, 3⟩)).numVertices ≤ a.numVertices :=
    initPreprocessProg_numVertices_le hmem hsafe.2.1
  have hlog_le : Nat.log 2 ((Memory.spec 0).clientResult s
      (initPreprocessProg ⟨a.numVertices, a.numEdges, 3⟩)).numVertices ≤
      Nat.log 2 a.numVertices := Nat.log_mono_right hnv
  dsimp only
  split_ifs <;> omega

private theorem optimalMSFNonEmptyProg_spec {w n : ℕ} (es : List (WeightedEdge n ℕ))
    (hw_fit : ∀ e ∈ es, Fits w e.weight)
    (hfit : Fits w (optimalMSFWordBound n es.length)) :
    let s := Memory.State.init (Kruskal.encode es)
    let prog := optimalMSFNonEmptyProg ⟨n, es.length⟩
    let outBase := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    optimalMSFNonEmptySafe w ⟨n, es.length⟩ s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    ∃ msfEs : List (WeightedEdge n ℕ),
      IsMinSpanningForest es msfEs ∧
      msfEs.length ≤ es.length ∧
      outputList s'.mem outBase = Kruskal.encodeEdges msfEs ∧
      Fits w (outBase + 3 * msfEs.length) ∧
      memoryCost prog s ≤
        30 * optDepthMN es.length n + 78800 * es.length + 651500 * n + 1814300 := by
  set s := Memory.State.init (Kruskal.encode es)
  have hwb := optimalMSFWordBound_ge n es.length
  have h16 : Fits w 16 := by fits
  have h24 : Fits w 24 := by fits
  have hs_fr : s.frontier = 3 * es.length + 3 := by
    simp [s, Memory.State.init, Kruskal.length_encode]
  have hwf : Memory.WellFormed w s :=
    Memory.wellFormed_init (Kruskal.inputFits_encode es (by fits) hw_fit)
      (by rw [Kruskal.length_encode]; fits)
  have hraw : HoldsEdges 3 es s.mem := holdsEdges_init (r := 0) es
  have hraw_bd : ∀ j < es.length,
      s.mem (3 + 3 * j) < n ∧ s.mem (3 + 3 * j + 1) < n := fun j hj => by
    obtain ⟨hu, hv, _⟩ := hraw j hj
    exact ⟨hu ▸ es[j].u.isLt, hv ▸ es[j].v.isLt⟩
  have hfit_init : Fits w (s.frontier + (21 * es.length + 3 * n + 1)) := by fits
  -- Stage 1: preprocessing indexes the edges and drops self-loops and heavier parallel edges.
  obtain ⟨pre, s₁, h_pre, h_s1, h1, hmod1, hpre1_2m, hpre1_n, hpre21_m, hpre_eb, hpre22_fr,
    hs1_fr, hwf1, es₀, hes₀_len, hes₀_holds, -, hself0, hinv0⟩ :=
    (initPreprocessProg_spec (n := n) h16 hwf hraw (by omega) hfit_init).exists_eq
  have hs_le_s1 := hmod1.1
  have hraw1 : HoldsEdges 3 es s₁.mem := holdsEdges_frame hraw fun a ha1 _ =>
    hmod1.mem_eq_of_not_mem (by omega) (Set.notMem_empty a)
  -- Stage 2: emit nothing, or solve the preprocessed graph by branch A or B.
  suffices h : (pre.numEdges = 0 → emitMSFEdgesSafe w ⟨3, 0, 0⟩ s₁) ∧
      (pre.numEdges ≠ 0 → optimalMSFPositiveSafe w
        ⟨es.length, pre.numVertices, pre.numEdges, pre.edgeBase⟩ s₁) ∧
      FramedTriple w s₁ (if pre.numEdges = 0 then emitMSFEdges ⟨3, 0, 0⟩
        else optimalMSFPositiveProg ⟨es.length, pre.numVertices, pre.numEdges, pre.edgeBase⟩)
        (30 * optDepthMN es.length n + 78700 * es.length + 651400 * n + 1814200) Set.univ
        (MSFEmitted w es) by
    obtain ⟨hs0, hs1, hft⟩ := h
    refine msfStage_iff.mpr ⟨⟨h16, ⟨h16, by dsimp only; omega, hfit_init, hraw_bd⟩, ?_⟩, ?_⟩
    · dsimp only
      rw [h_pre, h_s1]
      exact ⟨hs0, hs1⟩
    · unfold optimalMSFNonEmptyProg
      eapply FramedTriple.mono (hQ := fun _ _ => id)
      · framed_triple_step
        exact hft
      · linarith
  by_cases hm0 : pre.numEdges = 0
  · obtain ⟨hsafe0, hemit0⟩ := emitEmptyMSF_spec h16 hwf1 hraw1 (by omega) (hself0.mp hm0) (by fits)
    refine ⟨fun _ => hsafe0, fun h => absurd hm0 h, ?_⟩
    simp only [hm0, ↓reduceIte]
    exact hemit0.mono (by omega) fun _ _ => id
  · obtain ⟨r0, s₂, h_r0, h_s2, hl, -, hs2_eq, hr0_eq⟩ :=
      (iterLogProg_spec w 3 pre.numVertices s₁).exists_eq
    rw [hs2_eq] at h_s2 hl
    have hfit' : Fits w (s₁.frontier + 4570 * es.length + 760 * n +
        2 * es.length * max 1 (Nat.iterLog 3 n) + 97400) := by
      unfold optimalMSFWordBound at hfit
      fits
    have hA : r0 < 24 → optimalMSFBranchASafe w
        ⟨es.length, pre.numVertices, pre.numEdges, pre.edgeBase⟩ s₁ ∧
        FramedTriple w s₁ (optimalMSFBranchA
          ⟨es.length, pre.numVertices, pre.numEdges, pre.edgeBase⟩)
          (30 * optDepthMN es.length n + 78700 * es.length + 651400 * n + 1814200) Set.univ
          (MSFEmitted w es) :=
      fun hr24 => by
        have hA := optimalMSFBranchA_spec h16 hwf1 hpre1_n (by omega)
          (hr0_eq ▸ hr24) hraw1 (by omega) hes₀_holds (hes₀_len ▸ hpre22_fr) hinv0 (by fits)
        rw [hes₀_len] at hA
        exact ⟨hA.1, hA.2.mono (by omega) fun _ _ => id⟩
    have hB : ¬r0 < 24 → optimalMSFBranchBSafe w
        ⟨es.length, pre.numVertices, pre.numEdges, pre.edgeBase, r0⟩ s₁ ∧
        FramedTriple w s₁ (optimalMSFBranchB
          ⟨es.length, pre.numVertices, pre.numEdges, pre.edgeBase, r0⟩)
          (30 * optDepthMN es.length n + 78700 * es.length + 651400 * n + 1814200) Set.univ
          (MSFEmitted w es) :=
      fun hr24 => by
        have hB := optimalMSFBranchB_spec h16 hwf1 hpre1_n (by omega) (by omega)
          (by omega) hraw1 (by omega) hes₀_holds (hes₀_len ▸ hpre22_fr) hinv0 hfit'
        rw [hes₀_len, ← hr0_eq] at hB
        exact ⟨hB.1, hB.2.mono (by omega) fun _ _ => id⟩
    refine ⟨fun h => absurd h hm0, fun _ => ⟨h24, ?_⟩, ?_⟩
    · dsimp only
      rw [h_r0, h_s2]
      exact ⟨fun h => (hA h).1, fun h => (hB h).1⟩
    simp only [hm0, ↓reduceIte]
    exact (FramedTriple.call_eq hl (Set.subset_univ _)
      (FramedTriple.ite (fun h => (hA h).2) fun h => (hB h).2)).mono (Nat.zero_add _).le
      fun _ _ => id

/-! ## Section 6: Public Entry Point and Theorem 5.8 Specifications -/

/-- Top-level Pettie–Ramachandran deterministic minimum spanning forest program over
`Cslib.DataStructure.Memory.Prog`, returning the base address of a length-prefixed
`Kruskal.encodeEdges` array of minimum spanning forest edges. -/
def optimalMSFProg (a : OptimalMSFArgs) : Memory.Prog ℕ :=
  if a.numEdges = 0 then emitMSFEdges ⟨3, 0, 0⟩
  else optimalMSFNonEmptyProg a

/-- Native Word-RAM safety domain for `optimalMSFProg`. -/
def optimalMSFSafe (w : ℕ) (a : OptimalMSFArgs) (s : Memory.State) : Prop :=
  if a.numEdges = 0 then emitMSFEdgesSafe w ⟨3, 0, 0⟩ s
  else optimalMSFNonEmptySafe w a s

/-- Uniform `Realizes .exact` compilation certificate for `optimalMSFProg` (`O(m + log n + 1)`
local work from `iterLogProg 3` and the outer loop cutoff). -/
theorem realizes_optimalMSFProg :
    Realizes .exact optimalMSFProg WordEncoding.encode WordEncoding.encode
      optimalMSFSafe (fun a _ => 3 * (Nat.log 2 a.numVertices + 3) + (a.numEdges + 1)) := by
  have hraw : Realizes .exact optimalMSFProg WordEncoding.encode WordEncoding.encode
      optimalMSFSafe
      (fun a _ => if a.numEdges = 0 then 0
        else 3 * (Nat.log 2 a.numVertices + 3) + (a.numEdges + 1)) := by
    unfold optimalMSFProg
    realize [realizes_emitMSFEdges', realizes_optimalMSFNonEmptyProg]
    all_goals
      simp only [optimalMSFSafe] at h
      split_ifs at h
      first
        | exact h
        | (have h16 := h.1; fits)
  refine hraw.consequence (fun _ _ _ _ _ h => h) fun a _ => ?_
  split_ifs <;> omega

/-- Functional specification of `optimalMSFProg`: on `Memory.State.init (Kruskal.encode es)` at
any word width `w` with `∀ e ∈ es, Fits w e.weight` and
`Fits w (optimalMSFWordBound n es.length)`, `optimalMSFProg` halts safely and writes
`Kruskal.encodeEdges msfEs` for a minimum spanning forest `msfEs` in at most
`30 * optDepthMN es.length n + 78800 * es.length + 651500 * n + 1814300` memory operations. -/
theorem optimalMSFProg_spec {w n : ℕ} (es : List (WeightedEdge n ℕ))
    (hw_fit : ∀ e ∈ es, Fits w e.weight)
    (hfit : Fits w (optimalMSFWordBound n es.length)) :
    let s := Memory.State.init (Kruskal.encode es)
    let prog := optimalMSFProg ⟨n, es.length⟩
    let outBase := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    optimalMSFSafe w ⟨n, es.length⟩ s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    ∃ msfEs : List (WeightedEdge n ℕ),
      IsMinSpanningForest es msfEs ∧
      msfEs.length ≤ es.length ∧
      outputList s'.mem outBase = Kruskal.encodeEdges msfEs ∧
      Fits w (outBase + 3 * msfEs.length) ∧
      memoryCost prog s ≤
        30 * optDepthMN es.length n + 78800 * es.length + 651500 * n + 1814300 := by
  by_cases hm0 : es.length = 0
  · obtain rfl : es = [] := List.eq_nil_of_length_eq_zero hm0
    set s := Memory.State.init (Kruskal.encode ([] : List (WeightedEdge n ℕ)))
    have hwb := optimalMSFWordBound_ge n 0
    simp only [List.length_nil] at hfit
    have h16 : Fits w 16 := by fits
    have hwf : Memory.WellFormed w s :=
      Memory.wellFormed_init (Kruskal.inputFits_encode [] (by fits) fun _ h => by simp at h)
        (by rw [Kruskal.length_encode]; fits)
    have hs_fr : s.frontier = 3 := by simp [s, Memory.State.init, Kruskal.length_encode]
    obtain ⟨hsafe, hemit⟩ := emitEmptyMSF_spec h16 hwf (holdsEdges_init (r := 0) [])
      (by simp [hs_fr]) (fun _ h => by simp at h) (by rw [hs_fr]; fits)
    have hprog : optimalMSFProg ⟨n, ([] : List (WeightedEdge n ℕ)).length⟩ =
        emitMSFEdges ⟨3, 0, 0⟩ := by simp [optimalMSFProg]
    have hsafe' : optimalMSFSafe w ⟨n, ([] : List (WeightedEdge n ℕ)).length⟩ s := by
      simpa [optimalMSFSafe] using hsafe
    exact msfStage_iff.mpr ⟨hsafe', by rw [hprog]; exact hemit.mono (by omega) fun _ _ => id⟩
  · have hspec := optimalMSFNonEmptyProg_spec es hw_fit hfit
    have hprog : optimalMSFProg ⟨n, es.length⟩ = optimalMSFNonEmptyProg ⟨n, es.length⟩ := by
      simp [optimalMSFProg, hm0]
    have hsafe : optimalMSFSafe w ⟨n, es.length⟩ (Memory.State.init (Kruskal.encode es)) := by
      simpa [optimalMSFSafe, hm0] using hspec.1
    refine ⟨hsafe, ?_, ?_⟩
    · rw [hprog]; exact hspec.2.1
    · simpa [hprog] using hspec.2.2

/-- A step towards, not, Theorem 5.8 of [PettieRamachandran2002] (Section 5.1, p. 27), which
remains open in #8624: a **width-blind deterministic `O(optDepthMN m n + m + n + 1)` Word-RAM
minimum spanning forest program for word-sized natural weights**. The statement admits any
`Program .standard`, with no opaque-key or comparison-only condition on its use of the weights, and
its bound is equivalent to `O(m + n + 1)`, so it does not express optimality.

There exists a single fixed, width-blind (`¬prog.ReadsWidth`), random-free (`prog.IsRandFree`)
standard-basis Word-RAM program `prog : Program .standard r` and a universal constant `C : ℕ` such
that for every vertex count `n : ℕ`, every weighted undirected multigraph
`es : List (WeightedEdge n ℕ)` (`m = es.length`), and every word width `w : ℕ` satisfying
`Fits w (optimalMSFWordBound n m)` and `∀ e ∈ es, Fits w e.weight`, running `prog` from
`State.init (Kruskal.encode es)` halts in `steps ≤ C * (optDepthMN m n + m + n + 1)` instructions
(`ExecutesList`), outputting `Kruskal.encodeEdges msfEs` for a minimum spanning forest `msfEs` of
`es` (`IsMinSpanningForest es msfEs`). Logarithmic word width suffices for the workspace threshold
`optimalMSFWordBound n m`, with an additional `Fits w` fit condition for edge weights, and the
theorem allows any larger word width `w`. On raw multigraphs, edge saturation of `optDepthMN m n`
at `optDepthMN (n.choose 2) n` follows from `m > n.choose 2` (absorbing input scanning and
deduplication into `+ m`), while isolated vertices separately explain the `+ n` vertex overhead;
see `optimalMSF_simpleGraph_isMST_spec` for the `O(optDepthMN m n + 1)` bound on connected simple
graphs. -/
theorem optimalMSF_wordRAM_spec :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (n : ℕ) (es : List (WeightedEdge n ℕ)) (w : ℕ),
        (∀ e ∈ es, Fits w e.weight) →
        Fits w (optimalMSFWordBound n es.length) →
        ∃ steps : ℕ, ∃ msfEs : List (WeightedEdge n ℕ),
          ExecutesList w prog (State.init (Kruskal.encode es))
            (Kruskal.encodeEdges msfEs) steps ∧
          IsMinSpanningForest es msfEs ∧
          steps ≤ C * (optDepthMN es.length n + es.length + n + 1) := by
  obtain ⟨r, C, pc, prog₀, hnw₀, frontier, _, hprog⟩ :=
    realizes_optimalMSFProg.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  let prog := stripRand prog₀
  refine ⟨r, 1814320 * C + 2, prog, not_readsWidth_stripRand hnw₀, isRandFree_stripRand prog₀, ?_⟩
  intro n es w hw_fit hfit
  have hwb := optimalMSFWordBound_ge n es.length
  have hlayout : ∀ j : Fin 2, (Kruskal.encode es).getD j.val 0 =
      WordEncoding.encode (⟨n, es.length⟩ : OptimalMSFArgs) j := fun j => by fin_cases j <;> rfl
  have hk_le : 2 ≤ (Kruskal.encode es).length := by rw [Kruskal.length_encode]; omega
  have hfit_len1 : Fits w ((Kruskal.encode es).length + 1) := by
    rw [Kruskal.length_encode]; fits
  have hin : InputFits w (Kruskal.encode es) :=
    Kruskal.inputFits_encode es (by fits) hw_fit
  have hspec := optimalMSFProg_spec es hw_fit hfit
  dsimp only at hspec
  rcases hspec with ⟨hsafe, hv, msfEs, hmsf_msf, hmsf_len, hout_list, hfit_out, hcost⟩
  obtain ⟨y, steps0, hruns0, hhalt0, hmem0, _, hsteps0⟩ :=
    hprog w ⟨n, es.length⟩ (Kruskal.encode es) hlayout hk_le hfit_len1 hin hsafe hv
  have hres_w : (Memory.spec w).clientResult (Memory.State.init (Kruskal.encode es))
      (optimalMSFProg ⟨n, es.length⟩) =
      (Memory.spec 0).clientResult (Memory.State.init (Kruskal.encode es))
        (optimalMSFProg ⟨n, es.length⟩) := clientResult_width w _ _
  have hstate_w : (Memory.spec w).clientState (Memory.State.init (Kruskal.encode es))
      (optimalMSFProg ⟨n, es.length⟩) =
      (Memory.spec 0).clientState (Memory.State.init (Kruskal.encode es))
        (optimalMSFProg ⟨n, es.length⟩) := clientState_width w _ _
  have hout_eq : outputList y.mem (WordEncoding.encode (α := ℕ)
      ((Memory.spec w).clientResult (Memory.State.init (Kruskal.encode es))
        (optimalMSFProg ⟨n, es.length⟩)) 0) = Kruskal.encodeEdges msfEs := by
    have hmem_w : y.mem = ((Memory.spec 0).clientState (Memory.State.init (Kruskal.encode es))
        (optimalMSFProg ⟨n, es.length⟩)).mem := by
      change (memoryState frontier y).mem = _; rw [hmem0, hstate_w]
    change outputList y.mem ((Memory.spec w).clientResult (Memory.State.init (Kruskal.encode es))
      (optimalMSFProg ⟨n, es.length⟩)) = _
    rw [hres_w, hmem_w, hout_list]
  have hfit_list : Fits w (WordEncoding.encode (α := ℕ)
      ((Memory.spec w).clientResult (Memory.State.init (Kruskal.encode es))
        (optimalMSFProg ⟨n, es.length⟩)) 0 + (Kruskal.encodeEdges msfEs).length) := by
    change Fits w ((Memory.spec w).clientResult (Memory.State.init (Kruskal.encode es))
      (optimalMSFProg ⟨n, es.length⟩) + (Kruskal.encodeEdges msfEs).length)
    rw [hres_w, Kruskal.length_encodeEdges]; exact hfit_out
  have hex : ExecutesList w prog (State.init (Kruskal.encode es))
      (Kruskal.encodeEdges msfEs) (steps0 + 1) :=
    ⟨⟨pc, y⟩, steps0, _, runs_stripRand hruns0, step_stripRand_of_halt hhalt0,
      hout_eq, hfit_list, rfl⟩
  have hlog_n : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hbound : steps0 + 1 ≤
      (1814320 * C + 2) * (optDepthMN es.length n + es.length + n + 1) := by
    have hcost_w : memoryCost (optimalMSFProg ⟨n, es.length⟩)
        (Memory.State.init (Kruskal.encode es)) +
        (3 * (Nat.log 2 n + 3) + (es.length + 1)) + 1 ≤
        1814320 * (optDepthMN es.length n + es.length + n + 1) := by omega
    have hC1 : C * (1814320 * (optDepthMN es.length n + es.length + n + 1)) + 1 ≤
        (1814320 * C + 2) * (optDepthMN es.length n + es.length + n + 1) := by nlinarith
    dsimp only at hsteps0
    exact hsteps0.trans (by have hc_le := Nat.mul_le_mul_left C hcost_w; omega)
  exact ⟨steps0 + 1, msfEs, hex, hmsf_msf, hbound⟩

/-- Any multigraph minimum spanning forest `msfEs` of `graphEdges G wt` on a connected simple
graph `G : SimpleGraph (Fin n)` induces a Mathlib minimum spanning tree (`SimpleGraph.IsMST`)
`toSimpleGraph msfEs` of `G`. -/
theorem isMST_toSimpleGraph_of_isMinSpanningForest {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {wt : Sym2 (Fin n) → ℕ}
    (hconn : G.Connected) {msfEs : List (WeightedEdge n ℕ)}
    (hmsf : IsMinSpanningForest (graphEdges G wt) msfEs) :
    G.IsMST wt (toSimpleGraph msfEs) := by
  classical
  have hmax : Maximal (fun H => H ≤ G ∧ H.IsAcyclic) (toSimpleGraph msfEs) := by
    simpa only [toSimpleGraph_graphEdges] using hmsf.1.toSimpleGraph_maximal_isAcyclic
  have hle : toSimpleGraph msfEs ≤ G := hmax.prop.1
  have htree : (toSimpleGraph msfEs).IsTree := (hconn.maximal_le_isAcyclic_iff_isTree hle).mp hmax
  refine ⟨⟨hle, htree⟩, fun T' ⟨hle', hT'⟩ => ?_⟩
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  have hwt_msf : ∀ e ∈ msfEs, e.weight = wt e.sym2 := fun e he =>
    ((mem_graphEdges G wt e).mp (hmsf.1.1.subset he)).2.2
  have hsum_msf : (∑ z ∈ (toSimpleGraph msfEs).edgeFinset, wt z) = totalWeight msfEs := by
    have h := hmsf.1.2.1.sum_edgeFinset_toSimpleGraph wt hwt_msf; convert h
  have hsf_T' : IsSpanningForest (graphEdges G wt) (graphEdges T' wt) :=
    isSpanningForest_graphEdges_of_maximal_isAcyclic wt
      ((hconn.maximal_le_isAcyclic_iff_isTree hle').mpr hT')
  have hle_wt : totalWeight msfEs ≤ totalWeight (graphEdges T' wt) :=
    hmsf.2 (graphEdges T' wt) hsf_T'
  have hsum_T' : totalWeight (graphEdges T' wt) = ∑ z ∈ T'.edgeFinset, wt z := by
    convert totalWeight_graphEdges T' wt
  omega

/-- A step towards, not, Theorem 5.8 of [PettieRamachandran2002] (Section 5.1, p. 27), which
remains open in #8624: a **deterministic `O(optDepthMN m n + 1)` Word-RAM minimum spanning tree
program on connected simple graphs with word-sized natural weights**. The statement admits any
`Program .standard`, with no opaque-key or comparison-only condition on its use of the weights.
Since `m ≤ n.choose 2`, its bound is equivalent to `O(m + 1)` (`le_two_mul_optDepthMN` and
`exists_optDepthMN_le_linear`), so any linear-time algorithm for word-sized integer weights would
prove it, and it does not express optimality.

On connected `G : SimpleGraph (Fin n)` with `m = G.edgeFinset.card` edges and natural
weights `wt : Sym2 (Fin n) → ℕ` (allowing ties), for every word width `w : ℕ`
satisfying `Fits w (optimalMSFWordBound n m)` (logarithmic width suffices for this workspace
threshold, with the additional `Fits w` condition for edge weights, and any larger width `w` is
allowed), the width-blind, random-free standard-basis program `prog`
computes `Kruskal.encodeEdges msfEs` in `steps ≤ C * (optDepthMN m n + 1)` instructions,
certifying both `IsMinSpanningForest (graphEdges G wt) msfEs` (so `msfEs` consists of `n - 1`
canonical, duplicate-free, loop-free edges of `G` with preserved weights `e.weight = wt e.sym2`
and exact total weight) and `G.IsMST wt (toSimpleGraph msfEs)` (`m ≤ n.choose 2` matches exact-`m`
`optDepthMN` via `optDepthMN_eq_exact`, spanning-tree connectivity gives `n ≤ m + 1`, and
`le_two_mul_optDepthMN` absorbs `m` and `n` for `3 ≤ m`). -/
theorem optimalMSF_simpleGraph_isMST_spec :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (wt : Sym2 (Fin n) → ℕ)
        (w : ℕ),
        G.Connected →
        (∀ e ∈ graphEdges G wt, Fits w e.weight) →
        Fits w (optimalMSFWordBound n G.edgeFinset.card) →
        ∃ steps : ℕ, ∃ msfEs : List (WeightedEdge n ℕ),
          ExecutesList w prog (State.init (Kruskal.encode (graphEdges G wt)))
            (Kruskal.encodeEdges msfEs) steps ∧
          IsMinSpanningForest (graphEdges G wt) msfEs ∧
          G.IsMST wt (toSimpleGraph msfEs) ∧
          steps ≤ C * (optDepthMN G.edgeFinset.card n + 1) := by
  classical
  obtain ⟨r, C, prog, hnw, hrf, hspec⟩ := optimalMSF_wordRAM_spec
  refine ⟨r, 6 * C, prog, hnw, hrf, fun n G _ wt w hconn hw_fit hfit => ?_⟩
  have hfit' : Fits w (optimalMSFWordBound n (graphEdges G wt).length) := by rwa [length_graphEdges]
  obtain ⟨steps, msfEs, hex, hmsf, hst⟩ := hspec n (graphEdges G wt) w hw_fit hfit'
  rw [length_graphEdges] at hst
  have hmst : G.IsMST wt (toSimpleGraph msfEs) :=
    isMST_toSimpleGraph_of_isMinSpanningForest hconn hmsf
  have hn_le : n ≤ G.edgeFinset.card + 1 := by
    have htree_card : (toSimpleGraph msfEs).edgeFinset.card + 1 = Fintype.card (Fin n) := by
      convert hmst.1.2.card_edgeFinset
    have hcard_le : (toSimpleGraph msfEs).edgeFinset.card ≤ G.edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono hmst.1.1)
    rw [Fintype.card_fin] at htree_card; omega
  have hm_le : G.edgeFinset.card ≤ n.choose 2 := by
    simpa [Fintype.card_fin] using G.card_edgeFinset_le_card_choose_two
  have hsum_le : optDepthMN G.edgeFinset.card n + G.edgeFinset.card + n + 1 ≤
      6 * (optDepthMN G.edgeFinset.card n + 1) := by
    by_cases hm3 : 3 ≤ G.edgeFinset.card
    · have hn3 : 3 ≤ n := by
        by_contra hn_lt
        have hc : ∀ k < 3, k.choose 2 ≤ 1 := by decide
        have := hc n (by omega); omega
      have := le_two_mul_optDepthMN hm3 hn3 hm_le; omega
    · omega
  exact ⟨steps, msfEs, hex, hmsf, hmst, hst.trans (by nlinarith)⟩

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
