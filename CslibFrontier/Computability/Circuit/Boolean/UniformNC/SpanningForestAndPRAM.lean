/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import CslibFrontier.Algorithms.Lean.Scheduling.Precedence
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.USTCON
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Algorithms.Lean.Scheduling.Brent
import CslibFrontier.Computability.Circuit.Boolean.Encoding.LogSpace
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.NondeterministicLogSpace
import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.WordRAM.CodeSize
import CslibFrontier.Foundations.Data.Nat.Bitwise.CommonPrefix
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LogSpace
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.Space
import CslibFrontier.Tactic.WramOmega

/-!
# Deterministic Logspace / `L`-Uniform `NC²` MSF & `CREW`-to-`WordRAM`/`NC` Simulation

Deterministic parallel (`FL` / `L` / `LogspaceUniformNC 2`) minimum spanning forest search and
decision on arbitrary weighted multigraphs, together with write-conflict-free synchronous `CREW`
work-span scheduling ([Brent1974], Lemma 2), deterministic two-pass per-schedule lowering onto
`Cslib.WordRAM.Code Basis.standard`, `O(log n)`-round parallel pointer-jumping, and `L`-uniform
static-addressing 1-bit Boolean `CREW`-to-`LogspaceUniformNC` circuit compilation.

## Scope and honesty notes

* **Minimum spanning forest (`FL`, `L`, `LogspaceUniformNC 2`)**: proved unconditionally on
  canonical `MultiTapeTM` (`ComputableInLogSpace`, `L`) and fan-in-2 De Morgan circuits
  (`LogspaceUniformNC 2`) for arbitrary binary-encoded weighted multigraphs (allowing parallel
  edges, self-loops, disconnected components, duplicate weights, and arbitrarily large binary
  vertex/weight encodings), via quadratic tie-breaking `(m * m + 1) * w + idx` and Reingold's
  `USTCON_mem_L` [Reingold2008] composed with `L_subset_NL` and
  `mem_LogspaceUniformNC_two_of_recognizesInSpace` [Borodin1977].
* **Static-write `CREW` schedules to `WordRAM` and Brent scheduling**: each synchronous
  `CREWStage P M` carries static (data-independent) activation flags `active`, target addresses
  `writeAddr`, and executable `CREWOp M` instructions (constants, copies, `Basis.standard` binary
  operations, one-level indirect pointer-jumping `mem[mem[ptr]]`, and conditional selection) plus
  pairwise write-conflict freedom (`disjoint_writes`), without indirect or runtime-conditional
  writes. Word-width non-overflow (`CREWScheduleFits`) is required only on the reachable memory
  states `crewRunMemPrefix sched initMem.mem t` along the run, so overflowing-in-general binary
  operations (`.add`, `.mul`, `.shiftLeft`) are genuinely inhabitable whenever reachable operands
  stay within `w` bits. `execWithin_compileCREWToWordRAM` unrolls any `T`-stage schedule of active
  work `W` into loop-free, `rand`-free code with data-dependent branches for indirect loads
  and conditional selects. The assembled size is at most `16 * W + 2 * T + 1`. Execution takes
  at most `14 * W + 2 * T + 1`
  instructions (`ExecWithin`), using `[M, M + P)` as a Pass 1 scratch buffer while preserving
  `[0, M)` — an original per-schedule non-uniform lowering rather than an `O(1)`-code-size uniform
  `WordRAM` interpreter.
* **Static-addressing 1-bit Boolean `CREW` to `LogspaceUniformNC (k + 1)`**:
  `mem_LUniformNC_succ_of_uniformBoolCREWFamily` formalizes the write-resolution OR-tree
  depth-expansion compilation step (after [StockmeyerVishkin1984] and [Vollmer1999], Chapter 4) on
  `L`-uniform polynomial-processor static-addressing 1-bit Boolean `CREW` schedule families (all
  four cell addresses `condCell`, `writeCell`, `arg1`, `arg2` are fixed functions of `(n, t, p)`)
  with runtime conditional writes (`DisjointWrites`) and `O((log₂ n)^k)` stages, yielding
  `LogspaceUniformNC (k + 1)` circuits via
  `Cslib.Circuits.Circuit.LinearSpaceCode.computableInLogSpace`. Full arbitrary-word-width
  indirect-addressing PRAM-to-`LogspaceUniformNC` compilation is not claimed by this theorem.

## Main definitions

* `Cslib.Circuits.Boolean.ParallelMSF.msfTieWeight`: quadratic index tie-breaking weight
  `(m * m + 1) * w + idx`.
* `Cslib.Circuits.Boolean.ParallelMSF.strictLighterGraph`: strictly lighter simple threshold
  subgraph excluding self-loops and edges of tie-broken weight at least edge `i`.
* `Cslib.Circuits.Boolean.ParallelMSF.canonicalThresholdMSF`: cycle-property threshold MSF.
* `Cslib.Circuits.Boolean.ParallelMSF.RawWeightedEdge`,
  `Cslib.Circuits.Boolean.ParallelMSF.encRawWeightedEdge`,
  `Cslib.Circuits.Boolean.ParallelMSF.encWeightedEdgeList`,
  `Cslib.Circuits.Boolean.ParallelMSF.RawWeightedMultigraph`,
  `Cslib.Circuits.Boolean.ParallelMSF.encWeightedMultigraph`: raw weighted multigraph edges,
  multigraph records, and their `enc_structure` binary encodings.
* `Cslib.Circuits.Boolean.ParallelMSF.WeightedGraphEdgeQuery`,
  `Cslib.Circuits.Boolean.ParallelMSF.encWeightedGraphEdgeQuery`,
  `Cslib.Circuits.Boolean.ParallelMSF.WeightedGraphWeightBound`,
  `Cslib.Circuits.Boolean.ParallelMSF.encWeightedGraphWeightBound`: MSF decision instances and
  their `enc_structure` binary encodings.
* `Cslib.Circuits.Boolean.ParallelMSF.canonicalMSFEdgeSelected`,
  `Cslib.Circuits.Boolean.ParallelMSF.canonicalMSFMask`,
  `Cslib.Circuits.Boolean.ParallelMSF.canonicalMSFWeight`,
  `Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestEdgeMem`,
  `Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestWeightLe`: canonical MSF indicator bit,
  mask, weight, and decision problems.
* `Cslib.Circuits.Boolean.ParallelMSF.CREWOp`,
  `Cslib.Circuits.Boolean.ParallelMSF.CREWStage`,
  `Cslib.Circuits.Boolean.ParallelMSF.crewStageMem`,
  `Cslib.Circuits.Boolean.ParallelMSF.crewRunMemPrefix`,
  `Cslib.Circuits.Boolean.ParallelMSF.CREWScheduleFits`,
  `Cslib.Circuits.Boolean.ParallelMSF.crewRunMem`,
  `Cslib.Circuits.Boolean.ParallelMSF.crewActiveWork`,
  `Cslib.Circuits.Boolean.ParallelMSF.ActiveTask`,
  `Cslib.Circuits.Boolean.ParallelMSF.crewPrec`,
  `Cslib.Circuits.Boolean.ParallelMSF.MemRepresents`,
  `Cslib.Circuits.Boolean.ParallelMSF.compileCREWToWordRAM`: synchronous write-conflict-free
  static-write `CREW` schedule model, reachable-state non-overflow predicate, work-span precedence
  DAG, and per-schedule two-pass `WordRAM` unroller.
* `Cslib.Circuits.Boolean.ParallelMSF.boruvkaPointerJumpStage`,
  `Cslib.Circuits.Boolean.ParallelMSF.pointerJumpSchedule`: parallel pointer-jumping `CREW`
  schedule.
* `Cslib.Circuits.Boolean.ParallelMSF.CREWIndex`,
  `Cslib.Circuits.Boolean.ParallelMSF.encCREWIndex`,
  `Cslib.Circuits.Boolean.ParallelMSF.UniformBoolCREWFamily`: `L`-uniform polynomial-processor
  static-addressing 1-bit Boolean `CREW` schedule index and family with runtime conditional writes.

## Main results

* `Cslib.Circuits.Boolean.ParallelMSF.msfTieWeight_injective_of_lt`,
  `Cslib.Circuits.Boolean.ParallelMSF.msfTieWeight_lt_iff_of_lt`,
  `Cslib.Circuits.Boolean.ParallelMSF.sum_le_of_sum_msfTieWeight_le`: injectivity, lexicographic
  order, and arbitrary-subset sum monotonicity of quadratic tie-breaking.
* `Cslib.Circuits.Boolean.ParallelMSF.canonicalThresholdMSF_isMinSpanningForest`: cycle-property
  threshold characterization of the canonical tie-broken minimum spanning forest [Kruskal1956]
  [CLRS2009].
* `Cslib.Circuits.Boolean.ParallelMSF.canonicalMSFMask_map_weightedEdges`: exact agreement between
  `canonicalMSFMask` on raw multigraphs and `canonicalThresholdMSF` on `WeightedEdge n ℕ`.
* `Cslib.Circuits.Boolean.ParallelMSF.computableInLogSpace_canonicalMSFMask`: deterministic `FL`
  computation of the canonical MSF indicator mask [Reingold2008] [NisanTaShma1995].
* `Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestEdgeMem_mem_L`,
  `Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestWeightLe_mem_L`,
  `Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestEdgeMem_image_mem_LUniformNC_two`,
  `Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestWeightLe_image_mem_LUniformNC_two`:
  deterministic `L` and `LogspaceUniformNC 2` membership of MSF edge-membership and total-weight
  decision problems [Reingold2008] [Borodin1977].
* `Cslib.Circuits.Boolean.ParallelMSF.greedy_makespan_le_of_crewSchedule`,
  `Cslib.Circuits.Boolean.ParallelMSF.exists_brentSchedule_of_crewSchedule`: Brent work-span
  scheduling bounds on `CREW` active-task DAGs ([Brent1974], Lemma 2).
* `Cslib.Circuits.Boolean.ParallelMSF.size_compileCREWToWordRAM`,
  `Cslib.Circuits.Boolean.ParallelMSF.execWithin_compileCREWToWordRAM`: per-schedule work-time
  `WordRAM` unrolling (`14 * W + 2 * T + 1` instructions, `rand`-free, `Θ(W + T + 1)` code size) of
  any static-write synchronous `CREW` schedule under reachable-state non-overflow
  (`CREWScheduleFits`).
* `Cslib.Circuits.Boolean.ParallelMSF.crewRunMem_pointerJump_eq_iterate`,
  `Cslib.Circuits.Boolean.ParallelMSF.pointerJump_converges_in_log_rounds`: intermediate
  `2^R`-doubling and `O(log n)`-round rooted-forest flattening step by parallel pointer-jumping
  (after [ChongHanLam2001]; does not prove Chong–Han–Lam's `O(log n)`-time `EREW` PRAM MST
  algorithm, which remains open).
* `Cslib.Circuits.Boolean.ParallelMSF.mem_LUniformNC_succ_of_uniformBoolCREWFamily`:
  write-resolution OR-tree compilation of `O((log₂ n)^k)`-stage `L`-uniform static-addressing
  1-bit Boolean `CREW` schedules into `LogspaceUniformNC (k + 1)` (after [StockmeyerVishkin1984]
  and [Vollmer1999], Chapter 4).

## References

* [J. B. Kruskal, Jr., *On the Shortest Spanning Subtree of a Graph and the Traveling Salesman
  Problem*][Kruskal1956]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapters 23 and 27][CLRS2009]
* [O. Reingold, *Undirected connectivity in log-space*][Reingold2008]
* [N. Nisan and A. Ta-Shma, *Symmetric logspace is closed under complement*][NisanTaShma1995]
* [A. Borodin, *On Relating Time and Space to Size and Depth*][Borodin1977]
* [R. P. Brent, *The parallel evaluation of general arithmetic expressions*][Brent1974]
* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum spanning
  trees algorithm*][ChongHanLam2001]
* [L. Stockmeyer and U. Vishkin, *Simulation of Parallel Random Access Machines by
  Circuits*][StockmeyerVishkin1984]
* [H. Vollmer, *Introduction to Circuit Complexity*, Chapter 4][Vollmer1999]
-/

public section

namespace Cslib.Circuits.Boolean.ParallelMSF

open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.Lean.Scheduling.Precedence
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.WordRAM
open Cslib.DataStructure.DisjointSet
open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Part 1: Quadratic Tie-Breaking and Cycle-Property Threshold MSF -/

/-- Quadratic index tie-breaking weight `(m * m + 1) * w + idx`: strictly injective across
`idx < m` and strictly monotone with respect to subset weight sums on all subsets of `Fin m`. -/
@[expose] def msfTieWeight (m w idx : ℕ) : ℕ :=
  (m * m + 1) * w + idx

/-- `msfTieWeight m` is jointly injective in `(w, idx)` for `idx < m`. -/
theorem msfTieWeight_injective_of_lt {m w₁ w₂ i₁ i₂ : ℕ}
    (hi₁ : i₁ < m) (hi₂ : i₂ < m)
    (heq : msfTieWeight m w₁ i₁ = msfTieWeight m w₂ i₂) :
    w₁ = w₂ ∧ i₁ = i₂ := by
  have hm : m ≤ m * m := Nat.le_mul_self m
  have h1 : i₁ < m * m + 1 := by omega
  have h2 : i₂ < m * m + 1 := by omega
  dsimp only [msfTieWeight] at heq
  have hw : w₁ = w₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m * m + 1) * (w₁ + 1) ≤ (m * m + 1) * w₂ := Nat.mul_le_mul_left _ hlt
      rw [Nat.mul_succ] at this
      omega
    · have : (m * m + 1) * (w₂ + 1) ≤ (m * m + 1) * w₁ := Nat.mul_le_mul_left _ hgt
      rw [Nat.mul_succ] at this
      omega
  exact ⟨hw, by subst hw; omega⟩

/-- For `i₁, i₂ < m`, `msfTieWeight m` orders pairs `(w, i)` lexicographically. -/
theorem msfTieWeight_lt_iff_of_lt {m w₁ w₂ i₁ i₂ : ℕ}
    (hi₁ : i₁ < m) (hi₂ : i₂ < m) :
    msfTieWeight m w₁ i₁ < msfTieWeight m w₂ i₂ ↔ w₁ < w₂ ∨ (w₁ = w₂ ∧ i₁ < i₂) := by
  have hm : m ≤ m * m := Nat.le_mul_self m
  dsimp only [msfTieWeight]
  constructor
  · intro hlt
    rcases lt_trichotomy w₁ w₂ with h | rfl | h
    · exact Or.inl h
    · exact Or.inr ⟨rfl, by omega⟩
    · have : (m * m + 1) * (w₂ + 1) ≤ (m * m + 1) * w₁ := Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at this
      omega
  · rintro (h | ⟨rfl, h⟩)
    · have : (m * m + 1) * (w₁ + 1) ≤ (m * m + 1) * w₂ := Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at this
      omega
    · omega

private theorem sum_fin_val_lt_sq_add_one {m : ℕ} (S : Finset (Fin m)) :
    ∑ i ∈ S, i.val < m * m + 1 := by
  have hle : ∑ i ∈ S, i.val ≤ ∑ _i ∈ S, m :=
    Finset.sum_le_sum fun i _ => i.isLt.le
  have hcard : S.card ≤ m := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ S
  rw [Finset.sum_const, smul_eq_mul] at hle
  have hmul : S.card * m ≤ m * m := Nat.mul_le_mul_right m hcard
  omega

/-- Subset-sum monotonicity of quadratic tie-breaking: comparing tie-broken sums on arbitrary
subsets of `Fin m` preserves the original weight sum order. -/
theorem sum_le_of_sum_msfTieWeight_le {m : ℕ} (w : Fin m → ℕ) {S₁ S₂ : Finset (Fin m)}
    (h : ∑ i ∈ S₁, msfTieWeight m (w i) i.val ≤ ∑ i ∈ S₂, msfTieWeight m (w i) i.val) :
    ∑ i ∈ S₁, w i ≤ ∑ i ∈ S₂, w i := by
  have h1 : ∑ i ∈ S₁, msfTieWeight m (w i) i.val =
      (m * m + 1) * (∑ i ∈ S₁, w i) + ∑ i ∈ S₁, i.val := by
    simp only [msfTieWeight, Finset.sum_add_distrib, Finset.mul_sum]
  have h2 : ∑ i ∈ S₂, msfTieWeight m (w i) i.val =
      (m * m + 1) * (∑ i ∈ S₂, w i) + ∑ i ∈ S₂, i.val := by
    simp only [msfTieWeight, Finset.sum_add_distrib, Finset.mul_sum]
  rw [h1, h2] at h
  have hlt2 := sum_fin_val_lt_sq_add_one S₂
  by_contra hgt
  push Not at hgt
  have hmul : (m * m + 1) * ((∑ i ∈ S₂, w i) + 1) ≤ (m * m + 1) * (∑ i ∈ S₁, w i) :=
    Nat.mul_le_mul_left _ hgt
  rw [Nat.mul_succ] at hmul
  omega

/-- Strictly lighter simple threshold subgraph `G_{< i}` on `Fin n` excluding self-loops and edges
whose quadratic tie-broken weight is at least that of edge `i`. -/
@[expose] def strictLighterGraph {n : ℕ} (es : List (WeightedEdge n ℕ)) (i : Fin es.length) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b =>
    ∃ j : Fin es.length,
      (es[j.val]).u ≠ (es[j.val]).v ∧
      msfTieWeight es.length (es[j.val]).weight j.val <
        msfTieWeight es.length (es[i.val]).weight i.val ∧
      (((es[j.val]).u = a ∧ (es[j.val]).v = b) ∨
        ((es[j.val]).u = b ∧ (es[j.val]).v = a))

/-- Explicit edge list of all non-loop edges strictly lighter than edge `i` under `msfTieWeight`. -/
@[expose] def strictLighterEdges {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) : List (WeightedEdge n ℕ) :=
  (List.finRange es.length).filterMap fun j =>
    let e := es[j.val]
    if e.u ≠ e.v ∧
        msfTieWeight es.length e.weight j.val <
          msfTieWeight es.length (es[i.val]).weight i.val then
      some e
    else none

private theorem toSimpleGraph_strictLighterEdges {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) :
    toSimpleGraph (strictLighterEdges es i) = strictLighterGraph es i := by
  ext a b
  rw [toSimpleGraph_adj, strictLighterGraph, SimpleGraph.fromRel_adj]
  simp only [strictLighterEdges, List.mem_map, List.mem_filterMap, List.mem_finRange, true_and,
    WeightedEdge.sym2_eq]
  constructor
  · rintro ⟨⟨e, ⟨j, hj⟩, hsym⟩, hne⟩
    split_ifs at hj with hcond
    · injection hj with he
      subst he
      refine ⟨hne, Or.inl ⟨j, hcond.1, hcond.2, ?_⟩⟩
      rcases Sym2.eq_iff.mp hsym with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩
  · rintro ⟨hne, ⟨j, hne_j, hlt_j, hpair⟩ | ⟨j, hne_j, hlt_j, hpair⟩⟩
    · refine ⟨⟨es[j.val], ⟨j, ?_⟩, ?_⟩, hne⟩
      · exact ite_eq_left ⟨hne_j, hlt_j⟩
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
    · refine ⟨⟨es[j.val], ⟨j, ?_⟩, ?_⟩, hne⟩
      · exact ite_eq_left ⟨hne_j, hlt_j⟩
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Sym2.eq_swap
        · rfl

/-- Computable decidability of reachability in `strictLighterGraph es i` via `edgePartition`. -/
instance instDecidableRelReachableStrictLighterGraph {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) : DecidableRel (strictLighterGraph es i).Reachable := fun a b =>
  decidable_of_iff ((edgePartition (strictLighterEdges es i)).rel a b = true)
    (by rw [rel_edgePartition_iff_reachable, toSimpleGraph_strictLighterEdges])

/-- Cycle-property threshold selection of edges of `es`: retain edge `i` iff it is not a self-loop
and its endpoints are disconnected in `strictLighterGraph es i`. -/
@[expose] def canonicalThresholdMSF {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    List (WeightedEdge n ℕ) :=
  (List.finRange es.length).filterMap fun i =>
    let e := es[i.val]
    if e.u ≠ e.v ∧ ¬ (strictLighterGraph es i).Reachable e.u e.v then some e else none

private def tieBrokenEdge {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) : WeightedEdge n ℕ :=
  ⟨(es[i.val]).u, (es[i.val]).v, msfTieWeight es.length (es[i.val]).weight i.val⟩

private def tieBrokenEdges {n : ℕ} (es : List (WeightedEdge n ℕ)) : List (WeightedEdge n ℕ) :=
  (List.finRange es.length).map (tieBrokenEdge es)

private theorem nodup_weights_tieBrokenEdges {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    ((tieBrokenEdges es).map WeightedEdge.weight).Nodup := by
  rw [tieBrokenEdges, List.map_map]
  refine (List.nodup_finRange es.length).map fun i j hij => ?_
  have ⟨_, hidx⟩ := msfTieWeight_injective_of_lt i.isLt j.isLt hij
  exact Fin.ext hidx

private theorem kruskalScan_append {n : ℕ} {W : Type} (p : Partition n)
    (l₁ l₂ : List (WeightedEdge n W)) :
    kruskalScan p (l₁ ++ l₂) = kruskalScan p l₁ ++ kruskalScan (edgePartitionFrom p l₁) l₂ := by
  induction l₁ generalizing p with
  | nil => rfl
  | cons e l₁ ih =>
    rw [List.cons_append, kruskalScan_cons, kruskalScan_cons, edgePartitionFrom_cons]
    cases hrel : p.rel e.u e.v
    · simp only [Bool.not_false, ↓reduceIte, List.cons_append]
      exact congrArg (e :: ·) (ih (p.merge e.u e.v))
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Partition.merge_of_rel hrel]
      exact ih p

private theorem mem_kruskalScan_iff_of_sorted_nodup {n : ℕ} {sorted : List (WeightedEdge n ℕ)}
    (hsorted : sorted.Pairwise (fun a b => a.weight ≤ b.weight))
    (hnodup : (sorted.map WeightedEdge.weight).Nodup)
    {e : WeightedEdge n ℕ} (he : e ∈ sorted) :
    e ∈ kruskalScan (Partition.discrete n) sorted ↔
      (edgePartition (sorted.filter fun f =>
        decide (f.weight < e.weight))).rel e.u e.v = false := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
  rw [List.pairwise_append] at hsorted
  obtain ⟨hl₁_s, hl₂_s, hcross⟩ := hsorted
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnodup
  obtain ⟨_, ⟨he_not_l₂, _⟩, hdisj⟩ := hnodup
  have hl₁_lt : ∀ f ∈ l₁, f.weight < e.weight := fun f hf => by
    have hle := hcross f hf e List.mem_cons_self
    have hne : f.weight ≠ e.weight := fun h => by
      have hm1 : f.weight ∈ l₁.map WeightedEdge.weight := List.mem_map_of_mem hf
      have hm2 : e.weight ∈ e.weight :: l₂.map WeightedEdge.weight := List.mem_cons_self
      exact hdisj f.weight hm1 e.weight hm2 h
    omega
  have hl₂_gt : ∀ f ∈ l₂, e.weight < f.weight := fun f hf => by
    have hle := (List.pairwise_cons.mp hl₂_s).1 f hf
    have hne : e.weight ≠ f.weight := fun h => he_not_l₂ (h ▸ List.mem_map_of_mem hf)
    omega
  have hfilt : (l₁ ++ e :: l₂).filter (fun f => decide (f.weight < e.weight)) = l₁ := by
    rw [List.filter_append, List.filter_cons]
    have h1 : l₁.filter (fun f => decide (f.weight < e.weight)) = l₁ :=
      List.filter_eq_self.mpr fun f hf => decide_eq_true (hl₁_lt f hf)
    have h2 : l₂.filter (fun f => decide (f.weight < e.weight)) = [] :=
      List.filter_eq_nil_iff.mpr fun f hf => by
        simp only [decide_eq_true_eq]
        exact Nat.not_lt.mpr (hl₂_gt f hf).le
    simp only [h1, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, h2, List.append_nil]
  rw [hfilt, kruskalScan_append, kruskalScan_cons]
  have hnot_l₁ : e ∉ kruskalScan (Partition.discrete n) l₁ := fun hmem =>
    Nat.lt_irrefl e.weight (hl₁_lt e ((kruskalScan_sublist _ _).subset hmem))
  have hnot_l₂ : ∀ p, e ∉ kruskalScan p l₂ := fun p hmem =>
    Nat.lt_irrefl e.weight (hl₂_gt e ((kruskalScan_sublist _ _).subset hmem))
  change e ∈ kruskalScan (Partition.discrete n) l₁ ++
      (if !(edgePartition l₁).rel e.u e.v then
        e :: kruskalScan ((edgePartition l₁).merge e.u e.v) l₂
      else kruskalScan (edgePartition l₁) l₂) ↔ _
  cases hrel : (edgePartition l₁).rel e.u e.v
  · simp only [Bool.not_false, ↓reduceIte, List.mem_append, List.mem_cons, true_or, or_true]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append, hnot_l₁,
      hnot_l₂, or_self, Bool.true_eq_false]

private theorem edgePartitionFrom_map_weight {n : ℕ} {W₁ W₂ : Type}
    (f : WeightedEdge n W₁ → WeightedEdge n W₂)
    (hu : ∀ e, (f e).u = e.u) (hv : ∀ e, (f e).v = e.v)
    (p : Partition n) (es : List (WeightedEdge n W₁)) :
    edgePartitionFrom p (es.map f) = edgePartitionFrom p es := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, edgePartitionFrom_cons, hu, hv, ih]

private theorem edgePartition_map_tieBroken {n : ℕ} (es : List (WeightedEdge n ℕ))
    (idxs : List (Fin es.length)) :
    edgePartition (idxs.map fun i => es[i.val]) = edgePartition (idxs.map (tieBrokenEdge es)) := by
  rw [edgePartition, edgePartition,
    ← edgePartitionFrom_map_weight (W₁ := ℕ) (W₂ := ℕ)
      (fun e => ⟨e.u, e.v, 0⟩) (fun _ => rfl) (fun _ => rfl) (Partition.discrete n)
      (idxs.map fun i => es[i.val]),
    ← edgePartitionFrom_map_weight (W₁ := ℕ) (W₂ := ℕ)
      (fun e => ⟨e.u, e.v, 0⟩) (fun _ => rfl) (fun _ => rfl) (Partition.discrete n)
      (idxs.map (tieBrokenEdge es))]
  simp only [List.map_map, Function.comp_def, tieBrokenEdge]

private theorem exists_nodup_fin_of_sublist {α : Type*} {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    ∃ idxs : List (Fin l₂.length), idxs.Nodup ∧ idxs.map (fun i => l₂[i.val]) = l₁ := by
  induction h with
  | slnil => exact ⟨[], List.nodup_nil, rfl⟩
  | cons a _ ih =>
    obtain ⟨idxs, hnd, hmap⟩ := ih
    refine ⟨idxs.map Fin.succ, hnd.map (Fin.succ_injective _), ?_⟩
    simpa only [List.map_map, Function.comp_def, Fin.val_succ, List.getElem_cons_succ] using hmap
  | cons_cons a _ ih =>
    obtain ⟨idxs, hnd, hmap⟩ := ih
    refine ⟨⟨0, Nat.zero_lt_succ _⟩ :: idxs.map Fin.succ, List.nodup_cons.mpr ⟨?_, hnd.map
      (Fin.succ_injective _)⟩, ?_⟩
    · intro hmem
      obtain ⟨j, -, hj⟩ := List.mem_map.mp hmem
      exact Fin.succ_ne_zero j hj
    · simpa only [List.map_cons, List.map_map, Function.comp_def, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ] using congrArg (a :: ·) hmap

private theorem tieBroken_sel_isMinSpanningForest {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    IsMinSpanningForest (tieBrokenEdges es)
      (((List.finRange es.length).filter fun i : Fin es.length =>
          decide ((es[i.val]).u ≠ (es[i.val]).v ∧
            ¬ (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v)).map
        (tieBrokenEdge es)) := by
  let selPred : Fin es.length → Bool := fun i =>
    decide ((es[i.val]).u ≠ (es[i.val]).v ∧
      ¬ (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v)
  let selIdx : List (Fin es.length) := (List.finRange es.length).filter selPred
  let selTie : List (WeightedEdge n ℕ) := selIdx.map (tieBrokenEdge es)
  let K : List (WeightedEdge n ℕ) := kruskalEdges (tieBrokenEdges es)
  have hsorted := sortEdges_sorted (tieBrokenEdges es)
  have hperm_s := sortEdges_perm (tieBrokenEdges es)
  have hnodup_s : ((sortEdges (tieBrokenEdges es)).map WeightedEdge.weight).Nodup :=
    (hperm_s.map WeightedEdge.weight).nodup_iff.mpr (nodup_weights_tieBrokenEdges es)
  have hmem_K : ∀ i : Fin es.length, tieBrokenEdge es i ∈ K ↔ selPred i = true := by
    intro i
    have hi_mem : tieBrokenEdge es i ∈ sortEdges (tieBrokenEdges es) :=
      hperm_s.mem_iff.mpr (List.mem_map_of_mem (List.mem_finRange i))
    rw [show K = kruskalScan (Partition.discrete n) (sortEdges (tieBrokenEdges es)) from rfl,
      mem_kruskalScan_iff_of_sorted_nodup hsorted hnodup_s hi_mem]
    have hgraph_eq :
        toSimpleGraph ((sortEdges (tieBrokenEdges es)).filter
          fun f => decide (f.weight < (tieBrokenEdge es i).weight)) =
        strictLighterGraph es i := by
      have hpf : ((sortEdges (tieBrokenEdges es)).filter
          fun f => decide (f.weight < (tieBrokenEdge es i).weight)).Perm
          ((tieBrokenEdges es).filter
            fun f => decide (f.weight < (tieBrokenEdge es i).weight)) :=
        hperm_s.filter _
      rw [Perm.toSimpleGraph_eq hpf, ← toSimpleGraph_strictLighterEdges]
      ext a b
      rw [toSimpleGraph_adj, toSimpleGraph_adj]
      simp only [tieBrokenEdges, strictLighterEdges, List.mem_map, List.mem_filter,
        List.mem_filterMap, List.mem_finRange, true_and, WeightedEdge.sym2_eq, tieBrokenEdge]
      constructor
      · rintro ⟨⟨_, ⟨⟨j, rfl⟩, hlt⟩, hsym⟩, hne⟩
        refine ⟨⟨es[j.val], ⟨j, ?_⟩, hsym⟩, hne⟩
        have hne_j : (es[j.val]).u ≠ (es[j.val]).v := by
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne
          · exact hne.symm
        exact ite_eq_left ⟨hne_j, of_decide_eq_true hlt⟩
      · rintro ⟨⟨e, ⟨j, hj⟩, hsym⟩, hne⟩
        split_ifs at hj with hc
        · injection hj with he
          subst he
          exact ⟨⟨tieBrokenEdge es j, ⟨⟨j, rfl⟩, decide_eq_true hc.2⟩, hsym⟩, hne⟩
    rw [Bool.eq_false_iff, ne_eq, rel_edgePartition_iff_reachable, hgraph_eq]
    dsimp only [selPred, tieBrokenEdge]
    rw [decide_eq_true_iff]
    exact ⟨fun hn => ⟨fun heq => hn (heq ▸ SimpleGraph.Reachable.rfl), hn⟩, fun h => h.2⟩
  have hnodup_selTie : selTie.Nodup := by
    have hnd_idx : selIdx.Nodup := (List.nodup_finRange es.length).filter _
    refine hnd_idx.map fun i j hij => ?_
    have hw := congrArg WeightedEdge.weight hij
    exact Fin.ext (msfTieWeight_injective_of_lt i.isLt j.isLt hw).2
  have hnodup_K : K.Nodup :=
    (List.Nodup.of_map WeightedEdge.weight hnodup_s).sublist (kruskalScan_sublist _ _)
  have hperm_selTie : selTie.Perm K := by
    refine (List.perm_ext_iff_of_nodup hnodup_selTie hnodup_K).mpr fun e => ?_
    constructor
    · intro he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      exact (hmem_K i).mpr (List.mem_filter.mp hi).2
    · intro he
      have hsub := (kruskalEdges_subperm (tieBrokenEdges es)).subset he
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hsub
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange i, (hmem_K i).mp he⟩)
  have hKmin := kruskalEdges_isMinSpanningForest (tieBrokenEdges es)
  refine ⟨⟨hperm_selTie.subperm.trans hKmin.1.1,
    (Perm.isAcyclic_iff hperm_selTie).mpr hKmin.1.2.1,
    (Perm.edgePartition_eq hperm_selTie).trans hKmin.1.2.2⟩, fun F' hF' => ?_⟩
  rw [Perm.totalWeight_eq hperm_selTie]
  exact hKmin.2 F' hF'

/-- **Cycle-property threshold characterization of the canonical tie-broken MSF** [Kruskal1956]
[CLRS2009]: filtering `es` by non-loop non-reachability in `strictLighterGraph es i` yields an
exact minimum-weight spanning forest of `es` with respect to the original (possibly duplicate)
weights, handling parallel edges, self-loops, and disconnected components uniformly. -/
theorem canonicalThresholdMSF_isMinSpanningForest {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    IsMinSpanningForest es (canonicalThresholdMSF es) := by
  let selPred : Fin es.length → Bool := fun i =>
    decide ((es[i.val]).u ≠ (es[i.val]).v ∧
      ¬ (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v)
  let selIdx : List (Fin es.length) := (List.finRange es.length).filter selPred
  have hsel_eq : canonicalThresholdMSF es = selIdx.map (fun i => es[i.val]) := by
    dsimp only [canonicalThresholdMSF, selIdx, selPred]
    induction List.finRange es.length with
    | nil => rfl
    | cons i l ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases hc : (es[i.val]).u ≠ (es[i.val]).v ∧
          ¬ (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v
      · rw [ite_eq_left hc, decide_eq_true hc, ite_eq_left rfl, List.map_cons, ih]
      · rw [ite_eq_right hc, decide_eq_false hc, ite_eq_right Bool.false_ne_true, ih]
  let selTie : List (WeightedEdge n ℕ) := selIdx.map (tieBrokenEdge es)
  have hmin_tie : IsMinSpanningForest (tieBrokenEdges es) selTie :=
    tieBroken_sel_isMinSpanningForest es
  have hfr : (List.finRange es.length).map (fun i => es[i.val]) = es :=
    List.ext_getElem (by simp) fun k hk _ => by simp
  have hsub_sel : (canonicalThresholdMSF es).Subperm es := by
    rw [hsel_eq]
    have hsub : (selIdx.map fun i : Fin es.length => es[i.val]).Sublist
        ((List.finRange es.length).map fun i : Fin es.length => es[i.val]) :=
      List.filter_sublist.map (fun i : Fin es.length => es[i.val])
    rw [hfr] at hsub
    exact hsub.subperm
  have hpart_sel : edgePartition (canonicalThresholdMSF es) = edgePartition selTie :=
    hsel_eq ▸ edgePartition_map_tieBroken es selIdx
  have hpart_es : edgePartition es = edgePartition (tieBrokenEdges es) := by
    conv_lhs => rw [← hfr]
    exact edgePartition_map_tieBroken es (List.finRange es.length)
  have hlen_sel : (canonicalThresholdMSF es).length = selTie.length := by simp [hsel_eq, selTie]
  have hacyc_sel : IsAcyclic (canonicalThresholdMSF es) := by
    rw [isAcyclic_iff, hpart_sel, hlen_sel]
    exact (isAcyclic_iff selTie).mp hmin_tie.1.2.1
  refine ⟨⟨hsub_sel, hacyc_sel, hpart_sel.trans (hmin_tie.1.2.2.trans hpart_es.symm)⟩,
    fun F' hF' => ?_⟩
  obtain ⟨l₁, hl₁_perm, hl₁_sub⟩ := hF'.1
  obtain ⟨idxF', hidxF'_nd, hidxF'_map⟩ := exists_nodup_fin_of_sublist hl₁_sub
  let F'tie : List (WeightedEdge n ℕ) := idxF'.map (tieBrokenEdge es)
  have hF'tie_sub : F'tie.Subperm (tieBrokenEdges es) :=
    List.subperm_of_subset (hidxF'_nd.map fun i j hij =>
      Fin.ext (msfTieWeight_injective_of_lt i.isLt j.isLt (congrArg WeightedEdge.weight hij)).2)
      fun e he => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
        exact List.mem_map_of_mem (List.mem_finRange i)
  have hF'_part : edgePartition F' = edgePartition F'tie := by
    rw [← Perm.edgePartition_eq hl₁_perm, ← hidxF'_map]
    exact edgePartition_map_tieBroken es idxF'
  have hF'_len : F'.length = F'tie.length := by
    rw [← hl₁_perm.length_eq, ← hidxF'_map, List.length_map, List.length_map]
  have hF'tie_sf : IsSpanningForest (tieBrokenEdges es) F'tie :=
    ⟨hF'tie_sub,
      (isAcyclic_iff F'tie).mpr (by
        rw [← hF'_part, ← hF'_len]
        exact (isAcyclic_iff F').mp hF'.2.1),
      (hF'_part.symm.trans hF'.2.2).trans hpart_es⟩
  have hopt_tie := hmin_tie.2 F'tie hF'tie_sf
  have hselIdx_nd : selIdx.Nodup := (List.nodup_finRange es.length).filter _
  have hsum_sel : totalWeight (canonicalThresholdMSF es) =
      ∑ i ∈ selIdx.toFinset, (es[i.val]).weight := by
    rw [hsel_eq, totalWeight, List.map_map, List.sum_toFinset _ hselIdx_nd]
    rfl
  have hsum_F' : totalWeight F' = ∑ i ∈ idxF'.toFinset, (es[i.val]).weight := by
    rw [← Perm.totalWeight_eq hl₁_perm, ← hidxF'_map, totalWeight, List.map_map,
      List.sum_toFinset _ hidxF'_nd]
    rfl
  have hsum_selTie : totalWeight selTie =
      ∑ i ∈ selIdx.toFinset, msfTieWeight es.length (es[i.val]).weight i.val := by
    rw [totalWeight, List.map_map, List.sum_toFinset _ hselIdx_nd]
    rfl
  have hsum_F'tie : totalWeight F'tie =
      ∑ i ∈ idxF'.toFinset, msfTieWeight es.length (es[i.val]).weight i.val := by
    rw [totalWeight, List.map_map, List.sum_toFinset _ hidxF'_nd]
    rfl
  rw [hsum_sel, hsum_F']
  rw [hsum_selTie, hsum_F'tie] at hopt_tie
  exact sum_le_of_sum_msfTieWeight_le (fun i : Fin es.length => (es[i.val]).weight) hopt_tie

/-! ### Part 2: Deterministic `FL` Search and `L` / `LogspaceUniformNC 2` Decision for MSF -/

/-- Raw weighted undirected edge `(u, v, weight)` on natural-number vertex labels. -/
structure RawWeightedEdge where
  /-- First endpoint vertex index. -/
  u : ℕ
  /-- Second endpoint vertex index. -/
  v : ℕ
  /-- Nonnegative integer weight of the edge. -/
  weight : ℕ
deriving DecidableEq

/-- Binary encoding of `RawWeightedEdge` as framed `u`, framed `v`, and `weight`. -/
enc_structure encRawWeightedEdge : RawWeightedEdge logspace where
  u : encNat,
  v : encNat,
  weight : encNat

/-- Framed list of raw weighted undirected edges encoded in binary via `encRawWeightedEdge`. -/
abbrev encWeightedEdgeList : List RawWeightedEdge ↪ List Bool :=
  encList encRawWeightedEdge

/-- Weighted multigraph on `numVerts` vertices with raw edge list `edges` (allowing parallel edges,
self-loops, and duplicate weights). -/
structure RawWeightedMultigraph where
  /-- Number of vertices `n` (valid vertex indices are `< numVerts`). -/
  numVerts : ℕ
  /-- List of weighted undirected edges. -/
  edges : List RawWeightedEdge
deriving DecidableEq

/-- Binary encoding of `RawWeightedMultigraph` as framed `numVerts` followed by
`encWeightedEdgeList`. -/
enc_structure encWeightedMultigraph : RawWeightedMultigraph logspace where
  numVerts : encNat,
  edges : encWeightedEdgeList

/-- Encoded weighted multigraph instance on `numVerts` vertices with edge list `edges`
and queried edge index `queryIdx`. -/
structure WeightedGraphEdgeQuery where
  /-- Number of vertices `n` (valid vertex indices are `< numVerts`). -/
  numVerts : ℕ
  /-- Edge list (allowing parallel edges, self-loops, and duplicate weights). -/
  edges : List RawWeightedEdge
  /-- Zero-based index of the queried edge in `edges`. -/
  queryIdx : ℕ

/-- Binary encoding of `WeightedGraphEdgeQuery` as framed `numVerts`, framed `edges`, and
`queryIdx`. -/
enc_structure encWeightedGraphEdgeQuery : WeightedGraphEdgeQuery logspace where
  numVerts : encNat,
  edges : encWeightedEdgeList,
  queryIdx : encNat

/-- Encoded weighted multigraph weight-threshold decision instance on `numVerts` vertices. -/
structure WeightedGraphWeightBound where
  /-- Number of vertices `n` (valid vertex indices are `< numVerts`). -/
  numVerts : ℕ
  /-- Edge list. -/
  edges : List RawWeightedEdge
  /-- Upper bound on the total weight of the minimum spanning forest. -/
  weightBound : ℕ

/-- Binary encoding of `WeightedGraphWeightBound` as framed `numVerts`, framed `edges`, and
`weightBound`. -/
enc_structure encWeightedGraphWeightBound : WeightedGraphWeightBound logspace where
  numVerts : encNat,
  edges : encWeightedEdgeList,
  weightBound : encNat

/-- Whether a raw weighted edge is a valid non-loop edge on `Fin numVerts`. -/
@[expose] def rawEdgeValid (numVerts : ℕ) (e : RawWeightedEdge) : Bool :=
  decide (e.u < numVerts ∧ e.v < numVerts ∧ e.u ≠ e.v)

/-- Endpoint vertex ID at occurrence slot `a < 2 * edges.length` (even slots read `u`, odd slots
read `v`). -/
@[expose] def rawEdgeEndpoint (edges : List RawWeightedEdge) (a : ℕ) : ℕ :=
  let e := edges.getD (a / 2) ⟨0, 0, 0⟩
  if a % 2 = 0 then e.u else e.v

/-- Whether edge `j` has strictly smaller quadratic tie-broken weight than edge `i`. -/
@[expose] def rawEdgeLighter (edges : List RawWeightedEdge) (j i : ℕ) : Bool :=
  decide (msfTieWeight edges.length (edges.getD j ⟨0, 0, 0⟩).weight j <
    msfTieWeight edges.length (edges.getD i ⟨0, 0, 0⟩).weight i)

/-- Adjacency predicate on `2 * edges.length` endpoint-occurrence vertices: connect distinct slots
with identical vertex IDs (equality edges) and connect the two endpoints `{2 * j, 2 * j + 1}` of
every valid non-loop edge `j` strictly lighter than `i`. -/
@[expose] def thresholdAdj (numVerts : ℕ) (edges : List RawWeightedEdge) (i a b : ℕ) : Bool :=
  if a = b then false
  else if rawEdgeEndpoint edges a = rawEdgeEndpoint edges b then true
  else if a / 2 = b / 2 then
    rawEdgeValid numVerts (edges.getD (a / 2) ⟨0, 0, 0⟩) && rawEdgeLighter edges (a / 2) i
  else false

/-- Symmetry of `thresholdAdj`. -/
theorem thresholdAdj_symm (numVerts : ℕ) (edges : List RawWeightedEdge) (i a b : ℕ) :
    thresholdAdj numVerts edges i a b = thresholdAdj numVerts edges i b a := by
  unfold thresholdAdj
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ↓reduceIte]
    by_cases hep : rawEdgeEndpoint edges a = rawEdgeEndpoint edges b
    · simp only [hep, ↓reduceIte]
    · have hep' : rawEdgeEndpoint edges b ≠ rawEdgeEndpoint edges a := Ne.symm hep
      simp only [hep, hep', ↓reduceIte]
      by_cases hd : a / 2 = b / 2
      · simp only [hd, ↓reduceIte]
      · have hd' : b / 2 ≠ a / 2 := Ne.symm hd
        simp only [hd, hd', ↓reduceIte]

/-- Polynomial-size (`2 * edges.length` vertices, independent of binary `numVerts`) `USTCON`
instance testing whether the endpoints of edge `i` are connected via strictly lighter valid edges
of `edges`. -/
@[expose] def thresholdUSTCON (numVerts : ℕ) (edges : List RawWeightedEdge)
    (i : ℕ) : USTCONInstance :=
  if hi : i < edges.length then
    { n := 2 * edges.length
      adj := fun a b => thresholdAdj numVerts edges i a.val b.val
      symm := fun a b => thresholdAdj_symm numVerts edges i a.val b.val
      loopless := fun a => by simp [thresholdAdj]
      s := ⟨2 * i, by omega⟩
      t := ⟨2 * i + 1, by omega⟩ }
  else
    USTCONInstance.edgeTwo

/-- Canonical MSF indicator bit for edge `i` of `(numVerts, edges)`: `true` iff `i < edges.length`,
edge `i` is a valid non-loop edge on `Fin numVerts`, and its endpoints are disconnected in the
strictly lighter subgraph (`thresholdUSTCON numVerts edges i ∉ USTCON`). -/
@[expose] def canonicalMSFEdgeSelected (numVerts : ℕ) (edges : List RawWeightedEdge)
    (i : ℕ) : Bool :=
  if hi : i < edges.length then
    rawEdgeValid numVerts edges[i] &&
      !(edgePartition (graphEdges (thresholdUSTCON numVerts edges i).graph
        (fun _ => ()))).rel
        (thresholdUSTCON numVerts edges i).s (thresholdUSTCON numVerts edges i).t
  else false

/-- Canonical `edges.length`-bit indicator mask of the unique tie-broken minimum spanning forest
of `(numVerts, edges)`. -/
@[expose] def canonicalMSFMask (numVerts : ℕ) (edges : List RawWeightedEdge) : List Bool :=
  (List.range edges.length).map (canonicalMSFEdgeSelected numVerts edges)

/-- Total weight of the edges selected by `canonicalMSFMask numVerts edges`. -/
@[expose] def canonicalMSFWeight (numVerts : ℕ) (edges : List RawWeightedEdge) : ℕ :=
  ((List.range edges.length).map fun i =>
    if canonicalMSFEdgeSelected numVerts edges i then
      (edges.getD i ⟨0, 0, 0⟩).weight
    else 0).sum

/-- Decision problem: queried edge `q.queryIdx` belongs to the canonical minimum spanning forest
of `(q.numVerts, q.edges)`. -/
@[expose] def MinSpanningForestEdgeMem : Set WeightedGraphEdgeQuery :=
  {q | canonicalMSFEdgeSelected q.numVerts q.edges q.queryIdx = true}

/-- Decision problem: the canonical minimum spanning forest of `(inst.numVerts, inst.edges)` has
total weight at most `inst.weightBound`. -/
@[expose] def MinSpanningForestWeightLe : Set WeightedGraphWeightBound :=
  {inst | canonicalMSFWeight inst.numVerts inst.edges ≤ inst.weightBound}

private theorem rawEdges_getD {n : ℕ} (es : List (WeightedEdge n ℕ)) (j : Fin es.length) :
    (es.map fun e => (⟨e.u.val, e.v.val, e.weight⟩ : RawWeightedEdge)).getD j.val ⟨0, 0, 0⟩ =
      ⟨(es[j.val]).u.val, (es[j.val]).v.val, (es[j.val]).weight⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem j.isLt]
  rfl

private theorem thresholdUSTCON_reachable_imp {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) :
    let raw : List RawWeightedEdge := es.map fun e => ⟨e.u.val, e.v.val, e.weight⟩
    let J : USTCONInstance :=
      { n := 2 * raw.length
        adj := fun a b => thresholdAdj n raw i.val a.val b.val
        symm := fun a b => thresholdAdj_symm n raw i.val a.val b.val
        loopless := fun a => by simp [thresholdAdj]
        s := ⟨2 * i.val, by rw [List.length_map]; omega⟩
        t := ⟨2 * i.val + 1, by rw [List.length_map]; omega⟩ }
    J.graph.Reachable J.s J.t →
      (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v := by
  intro raw J
  have hlen : raw.length = es.length := List.length_map _
  have hraw_get := rawEdges_getD es
  have hep_lt : ∀ a : Fin (2 * raw.length), rawEdgeEndpoint raw a.val < n := fun a => by
    dsimp only [rawEdgeEndpoint]
    rw [hraw_get ⟨a.val / 2, by omega⟩]
    split_ifs
    · exact (es[a.val / 2]'(by omega)).u.isLt
    · exact (es[a.val / 2]'(by omega)).v.isLt
  have hep_fin : ∀ a : Fin (2 * raw.length),
      (⟨rawEdgeEndpoint raw a.val, hep_lt a⟩ : Fin n) =
        if a.val % 2 = 0 then (es[a.val / 2]'(by omega)).u else (es[a.val / 2]'(by omega)).v := by
    intro a
    apply Fin.ext
    dsimp only [rawEdgeEndpoint]
    rw [hraw_get ⟨a.val / 2, by omega⟩]
    split_ifs <;> rfl
  have hJs : (⟨rawEdgeEndpoint raw J.s.val, hep_lt J.s⟩ : Fin n) = (es[i.val]).u := by
    rw [hep_fin J.s, ite_eq_left (show J.s.val % 2 = 0 by dsimp only [J]; omega)]
    exact congrArg WeightedEdge.u (by simp only [J, show (2 * i.val) / 2 = i.val by omega])
  have hJt : (⟨rawEdgeEndpoint raw J.t.val, hep_lt J.t⟩ : Fin n) = (es[i.val]).v := by
    rw [hep_fin J.t, ite_eq_right (show J.t.val % 2 ≠ 0 by dsimp only [J]; omega)]
    exact congrArg WeightedEdge.v (by simp only [J, show (2 * i.val + 1) / 2 = i.val by omega])
  rintro ⟨w⟩
  have hwalk : ∀ {a b : Fin (2 * raw.length)}, J.graph.Walk a b →
      (strictLighterGraph es i).Reachable
        ⟨rawEdgeEndpoint raw a.val, hep_lt a⟩ ⟨rawEdgeEndpoint raw b.val, hep_lt b⟩ := by
    intro a b p
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons a b c hadj _ ih =>
      have hadj' : thresholdAdj n raw i.val a.val b.val = true := hadj
      dsimp only [thresholdAdj] at hadj'
      by_cases hab : a.val = b.val
      · simp only [hab, ↓reduceIte, Bool.false_eq_true] at hadj'
      · simp only [hab, ↓reduceIte] at hadj'
        by_cases hep : rawEdgeEndpoint raw a.val = rawEdgeEndpoint raw b.val
        · exact (show (⟨rawEdgeEndpoint raw a.val, hep_lt a⟩ : Fin n) =
              ⟨rawEdgeEndpoint raw b.val, hep_lt b⟩ from Fin.ext hep) ▸ ih
        · simp only [hep, ↓reduceIte] at hadj'
          by_cases hdiv : a.val / 2 = b.val / 2
          · simp only [hdiv, ↓reduceIte, Bool.and_eq_true] at hadj'
            obtain ⟨hval, hlt⟩ := hadj'
            let j : Fin es.length := ⟨b.val / 2, by omega⟩
            have hne_j : (es[j.val]).u ≠ (es[j.val]).v := by
              dsimp only [rawEdgeValid] at hval
              rw [show raw.getD (b.val / 2) ⟨0, 0, 0⟩ = raw.getD j.val ⟨0, 0, 0⟩ from rfl,
                hraw_get j] at hval
              exact fun h => (of_decide_eq_true hval).2.2 (congrArg Fin.val h)
            have hlt_j : msfTieWeight es.length (es[j.val]).weight j.val <
                msfTieWeight es.length (es[i.val]).weight i.val := by
              dsimp only [rawEdgeLighter] at hlt
              have hlt' := of_decide_eq_true hlt
              rw [show raw.getD (b.val / 2) ⟨0, 0, 0⟩ = raw.getD j.val ⟨0, 0, 0⟩ from rfl,
                hraw_get j, hraw_get i] at hlt'
              simpa only [hlen] using hlt'
            have hstep : (strictLighterGraph es i).Adj
                ⟨rawEdgeEndpoint raw a.val, hep_lt a⟩
                ⟨rawEdgeEndpoint raw b.val, hep_lt b⟩ := by
              rw [strictLighterGraph, SimpleGraph.fromRel_adj]
              refine ⟨fun h => hep (congrArg Fin.val h), Or.inl ⟨j, hne_j, hlt_j, ?_⟩⟩
              rw [hep_fin a, hep_fin b]
              rcases Nat.mod_two_eq_zero_or_one a.val with ha0 | ha1 <;>
                rcases Nat.mod_two_eq_zero_or_one b.val with hb0 | hb1
              · omega
              · left
                simp only [ha0, hb1, one_ne_zero, ↓reduceIte]
                exact ⟨congrArg WeightedEdge.u (by simp only [hdiv, j]), rfl⟩
              · right
                simp only [ha1, hb0, one_ne_zero, ↓reduceIte]
                exact ⟨rfl, congrArg WeightedEdge.v (by simp only [hdiv, j])⟩
              · omega
            exact hstep.reachable.trans ih
          · simp only [hdiv, ↓reduceIte, Bool.false_eq_true] at hadj'
  simpa only [hJs, hJt] using hwalk w

private theorem thresholdUSTCON_reachable_of {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) :
    let raw : List RawWeightedEdge := es.map fun e => ⟨e.u.val, e.v.val, e.weight⟩
    let J : USTCONInstance :=
      { n := 2 * raw.length
        adj := fun a b => thresholdAdj n raw i.val a.val b.val
        symm := fun a b => thresholdAdj_symm n raw i.val a.val b.val
        loopless := fun a => by simp [thresholdAdj]
        s := ⟨2 * i.val, by rw [List.length_map]; omega⟩
        t := ⟨2 * i.val + 1, by rw [List.length_map]; omega⟩ }
    (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v →
      J.graph.Reachable J.s J.t := by
  intro raw J
  have hlen : raw.length = es.length := List.length_map _
  have hraw_get := rawEdges_getD es
  have hu_ep (j : Fin es.length) : rawEdgeEndpoint raw (2 * j.val) = (es[j.val]).u.val := by
    dsimp only [rawEdgeEndpoint]
    rw [Nat.mul_div_right _ two_pos, Nat.mul_mod_right, ite_eq_left rfl, hraw_get j]
  have hv_ep (j : Fin es.length) : rawEdgeEndpoint raw (2 * j.val + 1) = (es[j.val]).v.val := by
    dsimp only [rawEdgeEndpoint]
    rw [show (2 * j.val + 1) / 2 = j.val by omega, show (2 * j.val + 1) % 2 = 1 by omega,
      ite_eq_right one_ne_zero, hraw_get j]
  have heq_reach : ∀ a b : Fin (2 * raw.length),
      rawEdgeEndpoint raw a.val = rawEdgeEndpoint raw b.val → J.graph.Reachable a b := by
    intro a b hep
    by_cases hab : a = b
    · exact hab ▸ SimpleGraph.Reachable.rfl
    · refine SimpleGraph.Adj.reachable ?_
      change thresholdAdj n raw i.val a.val b.val = true
      dsimp only [thresholdAdj]
      rw [ite_eq_right (fun h => hab (Fin.ext h)), ite_eq_left hep]
  rintro ⟨w⟩
  have hwalk : ∀ {x y : Fin n}, (strictLighterGraph es i).Walk x y →
      ∀ a b : Fin (2 * raw.length),
        rawEdgeEndpoint raw a.val = x.val → rawEdgeEndpoint raw b.val = y.val →
        J.graph.Reachable a b := by
    intro x y p
    induction p with
    | nil =>
      intro a b ha hb
      exact heq_reach a b (ha.trans hb.symm)
    | @cons x y z hadj _ ih =>
      intro a b ha hb
      rw [strictLighterGraph, SimpleGraph.fromRel_adj] at hadj
      have hex : ∃ j : Fin es.length, (es[j.val]).u ≠ (es[j.val]).v ∧
          msfTieWeight es.length (es[j.val]).weight j.val <
            msfTieWeight es.length (es[i.val]).weight i.val ∧
          (((es[j.val]).u = x ∧ (es[j.val]).v = y) ∨
            ((es[j.val]).u = y ∧ (es[j.val]).v = x)) := by
        rcases hadj.2 with ⟨j, h1, h2, h3⟩ | ⟨j, h1, h2, h3⟩
        · exact ⟨j, h1, h2, h3⟩
        · exact ⟨j, h1, h2, h3.symm⟩
      obtain ⟨j, hne_j, hlt_j, hpair⟩ := hex
      let uSlot : Fin (2 * raw.length) := ⟨2 * j.val, by omega⟩
      let vSlot : Fin (2 * raw.length) := ⟨2 * j.val + 1, by omega⟩
      have huv_adj : J.graph.Adj uSlot vSlot := by
        change thresholdAdj n raw i.val uSlot.val vSlot.val = true
        dsimp only [thresholdAdj]
        have hne_ep : rawEdgeEndpoint raw uSlot.val ≠ rawEdgeEndpoint raw vSlot.val := by
          rw [hu_ep j, hv_ep j]
          exact fun h => hne_j (Fin.ext h)
        rw [ite_eq_right (show uSlot.val ≠ vSlot.val by dsimp only [uSlot, vSlot]; omega),
          ite_eq_right hne_ep,
          ite_eq_left (show uSlot.val / 2 = vSlot.val / 2 by dsimp only [uSlot, vSlot]; omega),
          Bool.and_eq_true, show uSlot.val / 2 = j.val from Nat.mul_div_right _ two_pos]
        refine ⟨?_, ?_⟩
        · dsimp only [rawEdgeValid]
          rw [hraw_get j, decide_eq_true_iff]
          exact ⟨(es[j.val]).u.isLt, (es[j.val]).v.isLt, fun h => hne_j (Fin.ext h)⟩
        · dsimp only [rawEdgeLighter]
          rw [hraw_get j, hraw_get i, decide_eq_true_iff]
          simpa only [hlen] using hlt_j
      rcases hpair with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
      · exact (heq_reach a uSlot (ha.trans (by rw [hu_ep j, hux]))).trans
          (huv_adj.reachable.trans (ih vSlot b ((hv_ep j).trans (by rw [hvy])) hb))
      · exact (heq_reach a vSlot (ha.trans (by rw [hv_ep j, hvx]))).trans
          (huv_adj.symm.reachable.trans (ih uSlot b ((hu_ep j).trans (by rw [huy])) hb))
  exact hwalk w J.s J.t (hu_ep i) (hv_ep i)

/-- Exact equivalence between `canonicalMSFMask` on raw edge lists and `canonicalThresholdMSF` on
`List (WeightedEdge n ℕ)`. -/
theorem canonicalMSFMask_map_weightedEdges {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) :
    (canonicalMSFMask n (es.map fun e => ⟨e.u.val, e.v.val, e.weight⟩)).getD i.val false = true ↔
      (es[i.val]).u ≠ (es[i.val]).v ∧
        ¬ (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v := by
  let raw : List RawWeightedEdge := es.map fun e => ⟨e.u.val, e.v.val, e.weight⟩
  have hlen : raw.length = es.length := List.length_map _
  have hi : i.val < raw.length := by
    rw [hlen]
    exact i.isLt
  have hget : (canonicalMSFMask n raw).getD i.val false =
      canonicalMSFEdgeSelected n raw i.val := by
    rw [canonicalMSFMask, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  rw [hget, canonicalMSFEdgeSelected, dite_eq_left hi]
  have hraw_i : raw[i.val]'hi = ⟨(es[i.val]).u.val, (es[i.val]).v.val, (es[i.val]).weight⟩ := by
    simp [raw]
  let I := thresholdUSTCON n raw i.val
  have hpart : (edgePartition (graphEdges I.graph (fun _ => ()))).rel I.s I.t = true ↔
      I.graph.Reachable I.s I.t := by
    rw [rel_edgePartition_iff_reachable, toSimpleGraph_graphEdges]
  have hreach_iff : I.graph.Reachable I.s I.t ↔
      (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v := by
    have hI_eq : I =
        { n := 2 * raw.length
          adj := fun a b => thresholdAdj n raw i.val a.val b.val
          symm := fun a b => thresholdAdj_symm n raw i.val a.val b.val
          loopless := fun a => by simp [thresholdAdj]
          s := ⟨2 * i.val, by omega⟩
          t := ⟨2 * i.val + 1, by omega⟩ } := by
      dsimp only [I, thresholdUSTCON]
      rw [dite_eq_left hi]
    rw [hI_eq]
    exact ⟨thresholdUSTCON_reachable_imp es i, thresholdUSTCON_reachable_of es i⟩
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hpart, hreach_iff, hraw_i,
    rawEdgeValid, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨_, _, hne⟩, hnr⟩
    exact ⟨fun h => hne (congrArg Fin.val h), hnr⟩
  · rintro ⟨hne, hnr⟩
    exact ⟨⟨(es[i.val]).u.isLt, (es[i.val]).v.isLt, fun h => hne (Fin.ext h)⟩, hnr⟩

section LogSpaceMSF

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput

private theorem bits_getElem?_getD_eq_testBit (n k : ℕ) :
    n.bits[k]?.getD false = n.testBit k := by
  induction n using Nat.binaryRec' generalizing k with
  | zero => simp
  | bit b m h ih =>
    rw [Nat.bits_append_bit m b h]
    cases k with
    | zero => simp
    | succ k => simp [ih k, Nat.testBit_bit_succ]

private def natLtStep (p : (ℕ × Bool) × (ℕ × ℕ)) : Option (ℕ × Bool) :=
  let ((k, lt), (a, b)) := p
  let ba := (encNat a)[k]?
  let bb := (encNat b)[k]?
  if ba.isNone && bb.isNone then none
  else
    let x := ba.getD false
    let y := bb.getD false
    some (k + 1, if x != y then y else lt)

private theorem length_encOption_encBool_le (o : Option Bool) :
    (encOption encBool o).length ≤ 3 := by
  rcases o with _ | b <;> simp

private theorem natLtStep_inSpace :
    ComputableInSpaceWithOutput natLtStep
      (encProd (encProd encNat encBool) (encProd encNat encNat))
      (encOption (encProd encNat encBool))
      (fun p => (encProd encNat encBool p.fst).length +
        Nat.log2 (encProd encNat encNat p.snd).length) := by
  have hcov : CoversContext (encProd encNat encBool) (encProd encNat encNat)
      (fun p => (encProd encNat encBool p.fst).length +
        Nat.log2 (encProd encNat encNat p.snd).length) := .refl _
  have hbit {f : ℕ × ℕ → ℕ}
      (hf : ComputableInLogSpace f (encProd encNat encNat) encNat) :
      ComputableInSpaceWithOutput (fun p : (ℕ × Bool) × (ℕ × ℕ) => (encNat (f p.snd))[p.fst.fst]?)
        (encProd (encProd encNat encBool) (encProd encNat encNat)) (encOption encBool)
        (fun p => (encProd encNat encBool p.fst).length +
          Nat.log2 (encProd encNat encNat p.snd).length) := by
    have hlog : ComputableInLogSpace
        (fun p : (ℕ × Bool) × (ℕ × ℕ) => (encNat (f p.snd), p.fst.fst))
        (encProd (encProd encNat encBool) (encProd encNat encNat)) (encProd encBits encNat) := by
      logspace
    exact (computableInLogSpace_bitsGetElem?.comp hlog).inSpace_context ⟨2, fun p => by
      have ho := length_encOption_encBool_le ((encNat (f p.snd))[p.fst.fst]?)
      enc_len [Function.comp_apply]⟩
  have hba := hbit (ComputableInLogSpace.fst encNat encNat)
  have hbb := hbit (ComputableInLogSpace.snd encNat encNat)
  space [natLtStep]

private theorem computableInLogSpace_natLt :
    ComputableInLogSpace (fun p : ℕ × ℕ => decide (p.fst < p.snd))
      (encProd encNat encNat) encBool := by
  let traj (p : ℕ × ℕ) (j : ℕ) : ℕ × Bool := (j, decide (p.fst % 2 ^ j < p.snd % 2 ^ j))
  let steps (p : ℕ × ℕ) : ℕ := max p.fst.bits.length p.snd.bits.length
  have hloop := ComputableInSpaceWithOutput.loopWith (encA := encProd encNat encNat)
    (encR := encProd encNat encBool) (step := natLtStep) (init := fun _ => (0, false))
    (S := fun _ => 0) (B := fun p => 3 * (Nat.log2 (encProd encNat encNat p).length + 2))
    traj steps (budget_const (0, false)) natLtStep_inSpace
    (fun p => by simp [traj, Nat.mod_one])
    (fun p j hj => by
      dsimp only [natLtStep, traj]
      have hne : ¬ ((encNat p.fst)[j]?.isNone && (encNat p.snd)[j]?.isNone) = true := by
        simp only [encNat_apply, Bool.and_eq_true, Option.isNone_iff_eq_none,
          List.getElem?_eq_none_iff]
        dsimp only [steps] at hj
        omega
      rw [ite_eq_right hne]
      congr 1
      congr 1
      rw [encNat_apply, encNat_apply, bits_getElem?_getD_eq_testBit, bits_getElem?_getD_eq_testBit,
        Nat.mod_two_pow_succ_testBit, Nat.mod_two_pow_succ_testBit]
      have h1 : p.fst % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
      have h2 : p.snd % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
      cases p.fst.testBit j <;> cases p.snd.testBit j
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, zero_mul,
          add_zero]
      · simp only [bne_iff_ne, ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte,
          Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero]
        exact (decide_eq_true (by omega)).symm
      · simp only [bne_iff_ne, ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte,
          Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero]
        exact (decide_eq_false (by omega)).symm
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.toNat_true, one_mul,
          decide_eq_decide]
        exact (Nat.add_lt_add_iff_right (k := 2 ^ j)).symm)
    (fun p => by
      dsimp only [natLtStep, traj, encNat_apply]
      have h1 : p.fst.bits[steps p]? = none := List.getElem?_eq_none (le_max_left _ _)
      have h2 : p.snd.bits[steps p]? = none := List.getElem?_eq_none (le_max_right _ _)
      simp [h1, h2])
    (fun p j hj => by
      have hj_le : j ≤ (encProd encNat encNat p).length := by enc_len [steps, encNat_apply] at hj ⊢
      have hnat := length_encNat_le_log2 hj_le
      enc_len [traj] at hnat ⊢)
  have hres : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => (traj p (steps p)).snd)
      (encProd encNat encNat) encBool (fun p => Nat.log2 (encProd encNat encNat p).length) :=
    (snd' hloop).weaken ⟨10, fun p => by dsimp only; omega⟩
  refine hres.computableInLogSpace.congr_fun fun p => ?_
  dsimp only [traj]
  have h1 : p.fst < 2 ^ steps p :=
    (Nat.lt_size_self p.fst).trans_le (Nat.pow_le_pow_right two_pos
      (by rw [← Nat.size_eq_bits_len]; exact le_max_left _ _))
  have h2 : p.snd < 2 ^ steps p :=
    (Nat.lt_size_self p.snd).trans_le (Nat.pow_le_pow_right two_pos
      (by rw [← Nat.size_eq_bits_len]; exact le_max_right _ _))
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

@[local fun_prop]
private theorem natLt_logSpace {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInLogSpace f encIn encNat) (hg : ComputableInLogSpace g encIn encNat) :
    ComputableInLogSpace (fun a => decide (f a < g a)) encIn encBool :=
  computableInLogSpace_natLt.comp (ComputableInLogSpace.pair hf hg)

private theorem computableInLogSpace_listGetElem?_nat {β : Type} (enc : β ↪ List Bool) :
    ComputableInLogSpace (fun p : List β × ℕ => p.fst[p.snd]?)
      (encProd (encList enc) encNat) (encOption enc) := by
  have hlenU : ComputableInLogSpace (fun p : List β × ℕ => p.fst.length)
      (encProd (encList enc) encNat) encUnary :=
    ComputableInLogSpace.listLength.comp' (by logspace)
  have hlenN : ComputableInLogSpace (fun p : List β × ℕ => p.fst.length)
      (encProd (encList enc) encNat) encNat :=
    hlenU.unaryToBinary_inSpace.computableInLogSpace
  have hclampN : ComputableInLogSpace
      (fun p : List β × ℕ => if p.snd < p.fst.length then p.snd else 0)
      (encProd (encList enc) encNat) encNat := by logspace
  have hclamp_poly : PolyBounded (fun p : List β × ℕ => (encProd (encList enc) encNat p).length)
      (fun p : List β × ℕ => if p.snd < p.fst.length then p.snd else 0) :=
    PolyBounded.of_forall_le 1 1 fun p => by
      have hl : p.fst.length ≤ (encList enc p.fst).length := by
        induction p.fst with
        | nil => simp
        | cons a l ih =>
          enc_len
      have hp := length_le_encProd_left (encList enc) encNat p
      split_ifs
      · simp; omega
      · simp
  have hclampU : ComputableInLogSpace
      (fun p : List β × ℕ => if p.snd < p.fst.length then p.snd else 0)
      (encProd (encList enc) encNat) encUnary :=
    hclampN.toUnary_of_polyBounded hclamp_poly
  have hget : ComputableInLogSpace
      (fun p : List β × ℕ => p.fst[if p.snd < p.fst.length then p.snd else 0]?)
      (encProd (encList enc) encNat) (encOption enc) :=
    ComputableInLogSpace.getElem?' (ComputableInLogSpace.fst (encList enc) encNat) hclampU
  refine (by logspace : ComputableInLogSpace (fun p : List β × ℕ =>
      if p.snd < p.fst.length then p.fst[if p.snd < p.fst.length then p.snd else 0]? else none)
      (encProd (encList enc) encNat) (encOption enc)).congr_fun fun p => ?_
  by_cases h : p.snd < p.fst.length
  · simp [h]
  · simp only [h, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem computableInLogSpace_natDivMod_bounded {α : Type} {encA : α ↪ List Bool}
    {N : α → ℕ} (hN : ComputableInLogSpace N encA encNat)
    (hN_poly : PolyBounded (fun a => (encA a).length) N) :
    ComputableInLogSpace
      (fun p : ℕ × α => if p.fst < N p.snd * N p.snd then (p.fst / N p.snd, p.fst % N p.snd)
        else (0, 0))
      (encProd encNat encA) (encProd encNat encNat) := by
  obtain ⟨AN, DN, hAN⟩ := hN_poly.exists_le
  have hN2_sp : ComputableInSpaceWithOutput (fun a => N a * N a) encA encNat
      (fun a => Nat.log2 (encA a).length + 1) := by
    have hNs : ComputableInSpaceWithOutput N encA encNat (fun a => Nat.log2 (encA a).length + 1) :=
      (hN.inSpace_of_length_log ⟨Nat.size AN + 2 * DN + 2, fun a => by
        have := length_encNat_le_of_le_mul_pow (hAN a)
        have h1 : 1 ≤ Nat.log2 (encA a).length + 1 := Nat.le_add_left _ _
        nlinarith⟩).mono_le (fun _ => Nat.le_succ _)
    space
  have hN2_log : ComputableInLogSpace (fun a => N a * N a) encA encNat :=
    (hN2_sp.weaken ⟨2, fun _ => by dsimp only; omega⟩).computableInLogSpace
  have hcond : ComputableInLogSpace (fun p : ℕ × α => decide (p.fst < N p.snd * N p.snd))
      (encProd encNat encA) encBool :=
    natLt_logSpace (by logspace) (hN2_log.comp' (by logspace))
  have hN2_poly : PolyBounded (fun a => (encA a).length) (fun a => N a * N a) := by
    refine PolyBounded.of_forall_le (AN * AN) (2 * DN) fun a => ?_
    have h := hAN a
    calc N a * N a ≤ (AN * ((encA a).length + 1) ^ DN) * (AN * ((encA a).length + 1) ^ DN) :=
          Nat.mul_le_mul h h
      _ = AN * AN * ((encA a).length + 1) ^ (2 * DN) := by rw [two_mul, pow_add]; ring
  obtain ⟨A2, D2, hA2⟩ := hN2_poly.exists_le
  have htrue : ComputableInLogSpace
      ((fun p : ℕ × α => (p.fst / N p.snd, p.fst % N p.snd)) ∘ Subtype.val)
      ((Function.Embedding.subtype fun p : ℕ × α => decide (p.fst < N p.snd * N p.snd) = true).trans
        (encProd encNat encA))
      (encProd encNat encNat) := by
    let encSub := (Function.Embedding.subtype
      fun p : ℕ × α => decide (p.fst < N p.snd * N p.snd) = true).trans (encProd encNat encA)
    have hlog_le : ∀ x : {p : ℕ × α // decide (p.fst < N p.snd * N p.snd) = true},
        Nat.log2 (encA x.val.snd).length ≤ Nat.log2 (encSub x).length := fun x => by
      have hle : (encA x.val.snd).length ≤ (encSub x).length :=
        length_le_encProd_right encNat encA x.val
      simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) hle
    have hk_log : ComputableInLogSpace (fun x => x.val.fst) encSub encNat :=
      (ComputableInLogSpace.fst encNat encA).restrict _
    have hN_log : ComputableInLogSpace (fun x => N x.val.snd) encSub encNat :=
      (hN.comp (ComputableInLogSpace.snd encNat encA)).restrict _
    have hk_sp : ComputableInSpaceWithOutput (fun x => x.val.fst) encSub encNat
        (fun x => Nat.log2 (encSub x).length) :=
      hk_log.inSpace_of_length_log ⟨Nat.size A2 + 2 * D2 + 2, fun x => by
        have hlt : x.val.fst < N x.val.snd * N x.val.snd := of_decide_eq_true x.property
        have h1 : (encNat x.val.fst).length ≤ (encNat (N x.val.snd * N x.val.snd)).length :=
          length_encNat_mono hlt.le
        have h2 := length_encNat_le_of_le_mul_pow (hA2 x.val.snd)
        have h3 := hlog_le x
        have h4 : 1 ≤ Nat.log2 (encSub x).length + 1 := Nat.le_add_left _ _
        nlinarith⟩
    have hN_sp : ComputableInSpaceWithOutput (fun x => N x.val.snd) encSub encNat
        (fun x => Nat.log2 (encSub x).length) :=
      hN_log.inSpace_of_length_log ⟨Nat.size AN + 2 * DN + 2, fun x => by
        have h1 := length_encNat_le_of_le_mul_pow (hAN x.val.snd)
        have h3 := hlog_le x
        have h4 : 1 ≤ Nat.log2 (encSub x).length + 1 := Nat.le_add_left _ _
        nlinarith⟩
    exact (budget_prod (budget_natDiv hk_sp hN_sp) (budget_natMod hk_sp hN_sp)).computableInLogSpace
  refine (ComputableInLogSpace.ite_subtype hcond htrue
    ((ComputableInLogSpace.const (0, 0)).restrict _)).congr_fun fun p => ?_
  by_cases h : p.fst < N p.snd * N p.snd <;> simp [h]

private theorem computableInLogSpace_natDiv2 :
    ComputableInLogSpace (fun n : ℕ => n / 2) encNat encNat :=
  ComputableInLogSpace.of_tail fun n => by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rfl
      · simp [Nat.bit0_bits m hm.ne']
    · rw [encNat_apply, encNat_apply, Nat.bit1_bits m, List.tail_cons,
        show (2 * m + 1) / 2 = m by omega]

private theorem computableInLogSpace_natMod2Eq0 :
    ComputableInLogSpace (fun n : ℕ => decide (n % 2 = 0)) encNat encBool := by
  refine ((ComputableInLogSpace.bool_not (ComputableInLogSpace.bitsHeadD false)).comp
    (ComputableInLogSpace.of_eq (f := fun n : ℕ => encNat n) fun _ => rfl)).congr_fun fun n => ?_
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · decide
    · simp [Nat.bit0_bits m hm.ne']
  · simp [Nat.bit1_bits]

private theorem computableInLogSpace_rawEdgeAt {α : Type} {encA : α ↪ List Bool}
    {es : α → List RawWeightedEdge} {idx : α → ℕ}
    (hes : ComputableInLogSpace es encA encWeightedEdgeList)
    (hidx : ComputableInLogSpace idx encA encNat) :
    ComputableInLogSpace (fun a => (es a).getD (idx a) ⟨0, 0, 0⟩) encA encRawWeightedEdge := by
  have hget := (computableInLogSpace_listGetElem?_nat encRawWeightedEdge).comp
    (ComputableInLogSpace.pair hes hidx)
  exact ((ComputableInLogSpace.optionGetD (⟨0, 0, 0⟩ : RawWeightedEdge)).comp hget).congr_fun
    fun a => by simp [List.getD_eq_getElem?_getD]

private def thresholdAdjEntry (p : ℕ × WeightedGraphEdgeQuery) : Bool :=
  let ab := if p.fst < (2 * p.snd.edges.length) * (2 * p.snd.edges.length)
    then (p.fst / (2 * p.snd.edges.length), p.fst % (2 * p.snd.edges.length)) else (0, 0)
  if ab.fst = ab.snd then false
  else if rawEdgeEndpoint p.snd.edges ab.fst = rawEdgeEndpoint p.snd.edges ab.snd then true
  else if ab.fst / 2 = ab.snd / 2 then
    rawEdgeValid p.snd.numVerts (p.snd.edges.getD (ab.fst / 2) ⟨0, 0, 0⟩) &&
      (decide ((p.snd.edges.getD (ab.fst / 2) ⟨0, 0, 0⟩).weight <
          (p.snd.edges.getD p.snd.queryIdx ⟨0, 0, 0⟩).weight) ||
        (decide ((p.snd.edges.getD (ab.fst / 2) ⟨0, 0, 0⟩).weight =
          (p.snd.edges.getD p.snd.queryIdx ⟨0, 0, 0⟩).weight) &&
          decide (ab.fst / 2 < p.snd.queryIdx)))
  else false

@[local fun_prop]
private theorem rawEdgeValid_logSpace {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {e : α → RawWeightedEdge}
    (hn : ComputableInLogSpace n encIn encNat)
    (he : ComputableInLogSpace e encIn encRawWeightedEdge) :
    ComputableInLogSpace (fun a => rawEdgeValid (n a) (e a)) encIn encBool :=
  (by logspace : ComputableInLogSpace (fun a => decide ((e a).u < n a) &&
      (decide ((e a).v < n a) && !decide ((e a).u = (e a).v))) encIn encBool).congr_fun fun _ => by
    simp [rawEdgeValid]

private theorem computableInLogSpace_thresholdAdjEntry
    (hN_N : ComputableInLogSpace (fun q : WeightedGraphEdgeQuery => 2 * q.edges.length)
      encWeightedGraphEdgeQuery encNat)
    (hN_poly : PolyBounded (fun q => (encWeightedGraphEdgeQuery q).length)
      (fun q => 2 * q.edges.length)) :
    ComputableInLogSpace thresholdAdjEntry
      (encProd encNat encWeightedGraphEdgeQuery) encBool := by
  have hab := computableInLogSpace_natDivMod_bounded hN_N hN_poly
  have ha_f := ComputableInLogSpace.fst' hab
  have hb_f := ComputableInLogSpace.snd' hab
  have hes_p : ComputableInLogSpace (fun p : ℕ × WeightedGraphEdgeQuery => p.2.edges)
      (encProd encNat encWeightedGraphEdgeQuery) encWeightedEdgeList := by logspace
  have ha_div := computableInLogSpace_natDiv2.comp' ha_f
  have hb_div := computableInLogSpace_natDiv2.comp' hb_f
  have hea := computableInLogSpace_rawEdgeAt hes_p ha_div
  have heb := computableInLogSpace_rawEdgeAt hes_p hb_div
  have hei := computableInLogSpace_rawEdgeAt hes_p (idx := fun p => p.2.queryIdx) (by logspace)
  have hep {idx : ℕ × WeightedGraphEdgeQuery → ℕ}
      (hidx : ComputableInLogSpace idx (encProd encNat encWeightedGraphEdgeQuery) encNat)
      (he : ComputableInLogSpace (fun p => p.snd.edges.getD (idx p / 2) ⟨0, 0, 0⟩)
        (encProd encNat encWeightedGraphEdgeQuery) encRawWeightedEdge) :
      ComputableInLogSpace (fun p => rawEdgeEndpoint p.snd.edges (idx p))
        (encProd encNat encWeightedGraphEdgeQuery) encNat := by
    have := computableInLogSpace_natMod2Eq0.comp hidx
    logspace [rawEdgeEndpoint]
  have hep_a := hep ha_f hea
  have hep_b := hep hb_f heb
  let ab (p : ℕ × WeightedGraphEdgeQuery) :=
    if p.1 < 2 * p.2.edges.length * (2 * p.2.edges.length)
    then (p.1 / (2 * p.2.edges.length), p.1 % (2 * p.2.edges.length)) else (0, 0)
  have hbr : ComputableInLogSpace (fun p =>
      rawEdgeValid p.2.numVerts (p.2.edges.getD ((ab p).1 / 2) ⟨0, 0, 0⟩) &&
        (decide ((p.2.edges.getD ((ab p).1 / 2) ⟨0, 0, 0⟩).weight <
            (p.2.edges.getD p.2.queryIdx ⟨0, 0, 0⟩).weight) ||
          (decide ((p.2.edges.getD ((ab p).1 / 2) ⟨0, 0, 0⟩).weight =
            (p.2.edges.getD p.2.queryIdx ⟨0, 0, 0⟩).weight) &&
            decide ((ab p).1 / 2 < p.2.queryIdx))))
      (encProd encNat encWeightedGraphEdgeQuery) encBool := by logspace
  exact (ComputableInLogSpace.ite_decide (ComputableInLogSpace.equal ha_f hb_f)
    (ComputableInLogSpace.const false)
    (ComputableInLogSpace.ite_decide (ComputableInLogSpace.equal hep_a hep_b)
      (ComputableInLogSpace.const true)
      (ComputableInLogSpace.ite_decide (ComputableInLogSpace.equal ha_div hb_div) hbr
        (ComputableInLogSpace.const false)))).congr_fun fun _ => rfl

private theorem thresholdAdjEntry_eq_matrix (q : WeightedGraphEdgeQuery)
    (hi : q.queryIdx < q.edges.length) :
    let N := 2 * q.edges.length
    (STCONInstance.mk N
      (fun a b : Fin N => thresholdAdj q.numVerts q.edges q.queryIdx a.val b.val)
      ⟨2 * q.queryIdx, by omega⟩ ⟨2 * q.queryIdx + 1, by omega⟩).matrix =
    (List.range (N * N)).map fun k => thresholdAdjEntry (k, q) := by
  intro N
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  have hk_lt : k < N * N := by simpa using hk
  have hN_pos : 0 < N := by omega
  have ha_lt : k / N < N := (Nat.div_lt_iff_lt_mul hN_pos).mpr hk_lt
  have hb_lt : k % N < N := Nat.mod_lt k hN_pos
  have hget_m := STCONInstance.getD_matrix
    (STCONInstance.mk N
      (fun a b : Fin N => thresholdAdj q.numVerts q.edges q.queryIdx a.val b.val)
      ⟨2 * q.queryIdx, by omega⟩ ⟨2 * q.queryIdx + 1, by omega⟩)
    ⟨k / N, ha_lt⟩ ⟨k % N, hb_lt⟩
  have hidx_eq : k / N * N + k % N = k := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod k N
  rw [List.getD_eq_getElem?_getD, hidx_eq, List.getElem?_eq_getElem hk, Option.getD_some] at hget_m
  rw [hget_m, List.getElem_map, List.getElem_range]
  dsimp only [thresholdAdj, thresholdAdjEntry]
  rw [ite_eq_left hk_lt]
  by_cases hab_eq : k / N = k % N
  · rw [ite_eq_left hab_eq, ite_eq_left hab_eq]
  · rw [ite_eq_right hab_eq, ite_eq_right hab_eq]
    by_cases hep_eq : rawEdgeEndpoint q.edges (k / N) = rawEdgeEndpoint q.edges (k % N)
    · rw [ite_eq_left hep_eq, ite_eq_left hep_eq]
    · rw [ite_eq_right hep_eq, ite_eq_right hep_eq]
      by_cases hdiv_eq : k / N / 2 = k % N / 2
      · rw [ite_eq_left hdiv_eq, ite_eq_left hdiv_eq]
        congr 1
        have hj_lt : k / N / 2 < q.edges.length := by omega
        rw [Bool.eq_iff_iff, rawEdgeLighter, decide_eq_true_iff,
          msfTieWeight_lt_iff_of_lt hj_lt hi, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
      · rw [ite_eq_right hdiv_eq, ite_eq_right hdiv_eq]

private theorem computableInLogSpace_thresholdUSTCON :
    ComputableInLogSpace (fun q : WeightedGraphEdgeQuery =>
      thresholdUSTCON q.numVerts q.edges q.queryIdx) encWeightedGraphEdgeQuery encUSTCON := by
  have hedges := encWeightedGraphEdgeQuery_edges_logSpace
  have hqIdx := encWeightedGraphEdgeQuery_queryIdx_logSpace
  have hmU : ComputableInLogSpace (fun q : WeightedGraphEdgeQuery => q.edges.length)
      encWeightedGraphEdgeQuery encUnary := ComputableInLogSpace.listLength.comp hedges
  have hmN := hmU.unaryToBinary_inSpace.computableInLogSpace
  have hm_le : ∀ q : WeightedGraphEdgeQuery,
      q.edges.length ≤ (encWeightedGraphEdgeQuery q).length := fun q =>
    (length_le_length_encList encRawWeightedEdge q.edges).trans
      (encWeightedGraphEdgeQuery_edges_length_le q)
  have hN_U : ComputableInLogSpace (fun q : WeightedGraphEdgeQuery => 2 * q.edges.length)
      encWeightedGraphEdgeQuery encUnary :=
    (ComputableInLogSpace.unaryMulConst 2 hmU).congr_fun fun q => by omega
  have hN_N := hN_U.unaryToBinary_inSpace.computableInLogSpace
  have hN_poly : PolyBounded (fun q => (encWeightedGraphEdgeQuery q).length)
      (fun q => 2 * q.edges.length) :=
    PolyBounded.of_forall_le 2 1 fun q => by
      rw [pow_one]
      have := hm_le q
      omega
  have hclamp_N : ComputableInLogSpace
      (fun q : WeightedGraphEdgeQuery => if q.queryIdx < q.edges.length then q.queryIdx else 0)
      encWeightedGraphEdgeQuery encNat := by logspace
  have hclamp_poly : PolyBounded (fun q => (encWeightedGraphEdgeQuery q).length)
      (fun q => if q.queryIdx < q.edges.length then q.queryIdx else 0) :=
    PolyBounded.of_forall_le 1 1 fun q => by
      rw [pow_one]
      have := hm_le q
      split_ifs <;> omega
  have hclamp_U := hclamp_N.toUnary_of_polyBounded hclamp_poly
  have hs_U : ComputableInLogSpace
      (fun q : WeightedGraphEdgeQuery =>
        2 * (if q.queryIdx < q.edges.length then q.queryIdx else 0))
      encWeightedGraphEdgeQuery encUnary :=
    (ComputableInLogSpace.unaryMulConst 2 hclamp_U).congr_fun fun q => by omega
  have ht_U := ComputableInLogSpace.unaryAdd hs_U (ComputableInLogSpace.const 1)
  have hN2_sp : ComputableInSpaceWithOutput
      (fun q : WeightedGraphEdgeQuery => (2 * q.edges.length) * (2 * q.edges.length))
      encWeightedGraphEdgeQuery encNat
      (fun q => Nat.log2 (encWeightedGraphEdgeQuery q).length + 1) := by
    have hNs : ComputableInSpaceWithOutput (fun q : WeightedGraphEdgeQuery => 2 * q.edges.length)
        encWeightedGraphEdgeQuery encNat
        (fun q => Nat.log2 (encWeightedGraphEdgeQuery q).length + 1) :=
      (hN_N.inSpace_of_length_log ⟨4, fun q => by
        have hle := hm_le q
        have hsz : (encNat (2 * q.edges.length)).length ≤
            Nat.log2 (encWeightedGraphEdgeQuery q).length + 3 := by
          rw [length_encNat_eq_size]
          have := Nat.lt_log2_self (n := (encWeightedGraphEdgeQuery q).length)
          exact Nat.size_le.mpr (by rw [pow_succ, pow_succ]; omega)
        omega⟩).mono_le (fun _ => Nat.le_succ _)
    space
  have hN2_N := (hN2_sp.weaken ⟨2, fun _ => by dsimp only; omega⟩).computableInLogSpace
  have hN2_poly : PolyBounded (fun q => (encWeightedGraphEdgeQuery q).length)
      (fun q => (2 * q.edges.length) * (2 * q.edges.length)) :=
    PolyBounded.of_forall_le 4 2 fun q => by
      have h := hm_le q
      nlinarith
  have hmat := computableInLogSpace_mapRangeBool hN2_N hN2_poly
    (computableInLogSpace_thresholdAdjEntry hN_N hN_poly)
  have hfull : ComputableInLogSpace (fun q : WeightedGraphEdgeQuery =>
      if q.queryIdx < q.edges.length then
        (List.replicate (2 * q.edges.length) true ++
          [false] ++ (List.replicate (2 * (if q.queryIdx < q.edges.length then q.queryIdx else 0))
            true ++ [false] ++
            (List.replicate (2 * (if q.queryIdx < q.edges.length then q.queryIdx else 0) + 1) true
              ++ [false]))) ++
          (List.range ((2 * q.edges.length) * (2 * q.edges.length))).map
            (fun k => thresholdAdjEntry (k, q))
      else encUSTCON USTCONInstance.edgeTwo) encWeightedGraphEdgeQuery encBits := by logspace
  refine hfull.congr fun q => ?_
  by_cases hi : q.queryIdx < q.edges.length
  · rw [ite_eq_left hi, ite_eq_left hi]
    dsimp only [encUSTCON, Function.Embedding.coeFn_mk, USTCONInstance.encode,
      USTCONInstance.toSTCONInstance, STCONInstance.encode, thresholdUSTCON]
    rw [dite_eq_left hi]
    simp only [encBits_apply, List.append_assoc, List.cons_append, List.nil_append,
      thresholdAdjEntry_eq_matrix q hi]
  · rw [ite_eq_right hi]
    dsimp only [thresholdUSTCON]
    rw [dite_eq_right hi]
    rfl

private theorem computableInLogSpace_canonicalMSFEdgeSelected :
    ComputableInLogSpace (fun q : WeightedGraphEdgeQuery =>
      canonicalMSFEdgeSelected q.numVerts q.edges q.queryIdx)
      encWeightedGraphEdgeQuery encBool := by
  classical
  have hnumV := encWeightedGraphEdgeQuery_numVerts_logSpace
  have hedges := encWeightedGraphEdgeQuery_edges_logSpace
  have hqIdx := encWeightedGraphEdgeQuery_queryIdx_logSpace
  have hmN : ComputableInLogSpace (fun q : WeightedGraphEdgeQuery => q.edges.length)
      encWeightedGraphEdgeQuery encNat :=
    (ComputableInLogSpace.listLength.comp hedges).unaryToBinary_inSpace.computableInLogSpace
  have := computableInLogSpace_rawEdgeAt hedges hqIdx
  have := Cslib.USTCON.computableInLogSpace_decide.comp computableInLogSpace_thresholdUSTCON
  refine (by logspace : ComputableInLogSpace (fun q : WeightedGraphEdgeQuery =>
    decide (q.queryIdx < q.edges.length) &&
      (rawEdgeValid q.numVerts (q.edges.getD q.queryIdx ⟨0, 0, 0⟩) &&
        !(decide (thresholdUSTCON q.numVerts q.edges q.queryIdx ∈ USTCON))))
    encWeightedGraphEdgeQuery encBool).congr_fun fun q => ?_
  by_cases hi : q.queryIdx < q.edges.length
  · dsimp only [canonicalMSFEdgeSelected, Function.comp_apply]
    rw [dite_eq_left hi, decide_eq_true hi, Bool.true_and]
    have hgetD : q.edges.getD q.queryIdx ⟨0, 0, 0⟩ = q.edges[q.queryIdx] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hgetD]
    congr 1; congr 1
    rw [Bool.eq_iff_iff, rel_edgePartition_iff_reachable, toSimpleGraph_graphEdges]
    exact (decide_eq_true_iff).symm
  · dsimp only [canonicalMSFEdgeSelected, Function.comp_apply]
    rw [dite_eq_right hi, decide_eq_false hi, Bool.false_and]

private theorem list_count_true_map {α : Type*} (l : List α) (f : α → Bool) :
    (l.map f).count true = (l.map fun x => if f x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> simp [h, ih, Nat.add_comm]

private def msfColSum (numVerts : ℕ) (edges : List RawWeightedEdge) (k : ℕ) : ℕ :=
  ((List.range edges.length).map fun i =>
    if canonicalMSFEdgeSelected numVerts edges i &&
        (edges.getD i ⟨0, 0, 0⟩).weight.testBit k then 1 else 0).sum

private theorem msfColSum_le_length (numVerts : ℕ) (edges : List RawWeightedEdge) (k : ℕ) :
    msfColSum numVerts edges k ≤ edges.length := by
  unfold msfColSum
  have hle : ∀ l : List ℕ, (l.map fun i =>
      if canonicalMSFEdgeSelected numVerts edges i &&
          (edges.getD i ⟨0, 0, 0⟩).weight.testBit k then 1 else 0).sum ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      split_ifs <;> omega
  simpa only [List.length_range] using hle (List.range edges.length)

private theorem computableInLogSpace_msfColSum :
    ComputableInLogSpace
      (fun p : ℕ × WeightedGraphWeightBound => msfColSum p.snd.numVerts p.snd.edges p.fst)
      (encProd encNat encWeightedGraphWeightBound) encNat := by
  let encIn := encProd encNat encWeightedGraphWeightBound
  have hinst := ComputableInLogSpace.snd encNat encWeightedGraphWeightBound
  have hedges := encWeightedGraphWeightBound_edges_logSpace.comp hinst
  have hmN : ComputableInLogSpace (fun p : ℕ × WeightedGraphWeightBound => p.snd.edges.length)
      encIn encNat :=
    (ComputableInLogSpace.listLength.comp hedges).unaryToBinary_inSpace.computableInLogSpace
  have hm_poly : PolyBounded (fun p : ℕ × WeightedGraphWeightBound => (encIn p).length)
      (fun p : ℕ × WeightedGraphWeightBound => p.snd.edges.length) :=
    PolyBounded.of_forall_le 1 1 fun p => by
      rw [pow_one]
      have h1 : p.snd.edges.length ≤ (encWeightedEdgeList p.snd.edges).length :=
        length_le_length_encList encRawWeightedEdge p.snd.edges
      have h2 := encWeightedGraphWeightBound_edges_length_le p.snd
      have h3 : (encWeightedGraphWeightBound p.snd).length ≤ (encIn p).length :=
        length_le_encProd_right encNat encWeightedGraphWeightBound p
      omega
  have hi := ComputableInLogSpace.fst encNat encIn
  have hes : ComputableInLogSpace (fun q : ℕ × (ℕ × WeightedGraphWeightBound) => q.2.2.edges)
      (encProd encNat encIn) encWeightedEdgeList := by logspace
  have htoQ : ComputableInLogSpace
      (fun q : ℕ × (ℕ × WeightedGraphWeightBound) =>
        WeightedGraphEdgeQuery.mk q.snd.snd.numVerts q.snd.snd.edges q.fst)
      (encProd encNat encIn) encWeightedGraphEdgeQuery :=
    (by logspace : ComputableInLogSpace (fun q : ℕ × (ℕ × WeightedGraphWeightBound) =>
      (q.2.2.numVerts, q.2.2.edges, q.1)) (encProd encNat encIn)
      (encProd encNat (encProd encWeightedEdgeList encNat))).congr fun _ => rfl
  have hsel := computableInLogSpace_canonicalMSFEdgeSelected.comp htoQ
  have hw := encRawWeightedEdge_weight_logSpace.comp (computableInLogSpace_rawEdgeAt hes hi)
  have hbit : ComputableInLogSpace
      (fun q : ℕ × (ℕ × WeightedGraphWeightBound) =>
        (q.snd.snd.edges.getD q.fst ⟨0, 0, 0⟩).weight.testBit q.snd.fst)
      (encProd encNat encIn) encBool := by
    have := computableInLogSpace_bitsGetElem?.comp' (by logspace : ComputableInLogSpace
      (fun q : ℕ × (ℕ × WeightedGraphWeightBound) =>
        (encNat (q.2.2.edges.getD q.1 ⟨0, 0, 0⟩).weight, q.2.1))
      (encProd encNat encIn) (encProd encBits encNat))
    exact (by logspace : ComputableInLogSpace (fun q : ℕ × (ℕ × WeightedGraphWeightBound) =>
      ((encNat (q.2.2.edges.getD q.1 ⟨0, 0, 0⟩).weight)[q.2.1]?).getD false)
      (encProd encNat encIn) encBool).congr_fun fun q => (bits_getElem?_getD_eq_testBit _ _).symm
  have hbits := computableInLogSpace_mapRangeBool hmN hm_poly
    (by logspace : ComputableInLogSpace (fun q : ℕ × (ℕ × WeightedGraphWeightBound) =>
      canonicalMSFEdgeSelected q.2.2.numVerts q.2.2.edges q.1 &&
        (q.2.2.edges.getD q.1 ⟨0, 0, 0⟩).weight.testBit q.2.1) (encProd encNat encIn) encBool)
  exact ((ComputableInLogSpace.bitsCount true).unaryToBinary.comp hbits).congr_fun fun p => by
    simp only [Function.comp_apply, msfColSum]
    exact (list_count_true_map _ _).symm

private theorem list_sum_mod_two_pow (l : List ℕ) (k : ℕ) :
    (l.map (· % 2 ^ k)).sum % 2 ^ k = l.sum % 2 ^ k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, ih, Nat.mod_mod, ← Nat.add_mod]

private theorem list_sum_mod_two_pow_succ (l : List ℕ) (k : ℕ) :
    (l.map (· % 2 ^ (k + 1))).sum =
      (l.map (· % 2 ^ k)).sum + 2 ^ k * (l.map fun x => if x.testBit k then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      ih, Nat.mod_two_pow_succ_testBit]
    cases a.testBit k <;> simp <;> ring

private theorem list_sum_mod_two_pow_div_le (l : List ℕ) (k : ℕ) :
    (l.map (· % 2 ^ k)).sum / 2 ^ k ≤ l.length := by
  have hsum : (l.map (· % 2 ^ k)).sum ≤ l.length * 2 ^ k := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hlt : a % 2 ^ k < 2 ^ k := Nat.mod_lt a (Nat.two_pow_pos k)
      rw [Nat.succ_mul]
      omega
  exact Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm] using hsum)

private theorem list_sum_carry_and_bit (l : List ℕ) (k : ℕ) :
    let c : ℕ := (l.map (· % 2 ^ k)).sum / 2 ^ k
    let col : ℕ := (l.map fun x => if x.testBit k then (1 : ℕ) else 0).sum
    (l.map (· % 2 ^ (k + 1))).sum / 2 ^ (k + 1) = (c + col) / 2 ∧
      l.sum.testBit k = decide (1 ≤ (c + col) % 2) := by
  dsimp only
  set c : ℕ := (l.map (· % 2 ^ k)).sum / 2 ^ k
  set col : ℕ := (l.map fun x => if x.testBit k then (1 : ℕ) else 0).sum
  have hdiv : 2 ^ k * c + l.sum % 2 ^ k = (l.map (· % 2 ^ k)).sum := by
    rw [← list_sum_mod_two_pow l k]
    exact Nat.div_add_mod _ _
  have hq : 2 * ((c + col) / 2) + (c + col) % 2 = c + col := Nat.div_add_mod _ _
  have hr : (c + col) % 2 < 2 := Nat.mod_lt _ two_pos
  have hrem : l.sum % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hlt : l.sum % 2 ^ k + 2 ^ k * ((c + col) % 2) < 2 ^ (k + 1) := by
    have hr1 : (c + col) % 2 ≤ 1 := by omega
    have hm : 2 ^ k * ((c + col) % 2) ≤ 2 ^ k := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ k) hr1
    rw [pow_succ]; omega
  have hsucc : (l.map (· % 2 ^ (k + 1))).sum =
      2 ^ (k + 1) * ((c + col) / 2) + (l.sum % 2 ^ k + 2 ^ k * ((c + col) % 2)) := by
    calc (l.map (· % 2 ^ (k + 1))).sum
        = (l.map (· % 2 ^ k)).sum + 2 ^ k * col := list_sum_mod_two_pow_succ l k
      _ = 2 ^ k * (c + col) + l.sum % 2 ^ k := by rw [← hdiv]; ring
      _ = 2 ^ k * (2 * ((c + col) / 2) + (c + col) % 2) + l.sum % 2 ^ k := by rw [hq]
      _ = 2 ^ (k + 1) * ((c + col) / 2) + (l.sum % 2 ^ k + 2 ^ k * ((c + col) % 2)) := by
          rw [pow_succ]; ring
  constructor
  · rw [hsucc, Nat.mul_add_div (Nat.two_pow_pos (k + 1)), Nat.div_eq_of_lt hlt, add_zero]
  · have hmod : l.sum % 2 ^ (k + 1) = l.sum % 2 ^ k + 2 ^ k * ((c + col) % 2) := by
      rw [← list_sum_mod_two_pow l (k + 1), hsucc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [Nat.mod_two_pow_succ_testBit] at hmod
    have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
    cases hb : l.sum.testBit k <;>
      simp only [hb, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero] at hmod
    · have : (c + col) % 2 = 0 := by nlinarith
      simp [this]
    · have : (c + col) % 2 = 1 := by nlinarith
      simp [this]

private def msfWeightLeStep (p : ((ℕ × ℕ) × Bool) × WeightedGraphWeightBound) :
    Option ((ℕ × ℕ) × Bool) :=
  let (((k, carry), le), inst) := p
  let limit := 2 * (encWeightedGraphWeightBound inst).length + 1
  if limit ≤ k then none
  else
    let col := msfColSum inst.numVerts inst.edges k
    let tot := carry + col
    let sBit := decide (1 ≤ tot % 2)
    let bBit := (encNat inst.weightBound)[k]?.getD false
    some ((k + 1, tot / 2), if sBit != bBit then bBit else le)

private abbrev encMSFReg : ((ℕ × ℕ) × Bool) ↪ List Bool :=
  encProd (encProd encNat encNat) encBool

private theorem msfWeightLeStep_inSpace :
    ComputableInSpaceWithOutput msfWeightLeStep
      (encProd encMSFReg encWeightedGraphWeightBound) (encOption encMSFReg)
      (fun p => (encMSFReg p.fst).length +
        Nat.log2 (encWeightedGraphWeightBound p.snd).length) := by
  have hcov : CoversContext encMSFReg encWeightedGraphWeightBound
      (fun p => (encMSFReg p.fst).length + Nat.log2 (encWeightedGraphWeightBound p.snd).length) :=
    .refl _
  have hreg := budget_registers hcov
  have hlen_log : ComputableInLogSpace
      (fun p : ((ℕ × ℕ) × Bool) × WeightedGraphWeightBound =>
        (encWeightedGraphWeightBound p.snd).length)
      (encProd encMSFReg encWeightedGraphWeightBound) encNat :=
    (computableInLogSpace_bitsLength.comp
      (by logspace : ComputableInLogSpace
        (fun p : ((ℕ × ℕ) × Bool) × WeightedGraphWeightBound =>
          encWeightedGraphWeightBound p.snd)
        (encProd encMSFReg encWeightedGraphWeightBound) encBits)).congr_fun fun _ => rfl
  have hL : ComputableInSpaceWithOutput
      (fun p : ((ℕ × ℕ) × Bool) × WeightedGraphWeightBound =>
        (encWeightedGraphWeightBound p.snd).length)
      (encProd encMSFReg encWeightedGraphWeightBound) encNat
      (fun p => (encMSFReg p.fst).length + Nat.log2 (encWeightedGraphWeightBound p.snd).length) :=
    hlen_log.inSpace_context ⟨2, fun p => by
      dsimp only
      have hnat := length_encNat_le_log2 (le_refl (encWeightedGraphWeightBound p.snd).length)
      omega⟩
  have hcol_log : ComputableInLogSpace
      (fun p : ((ℕ × ℕ) × Bool) × WeightedGraphWeightBound =>
        msfColSum p.snd.numVerts p.snd.edges p.fst.fst.fst)
      (encProd encMSFReg encWeightedGraphWeightBound) encNat :=
    (computableInLogSpace_msfColSum.comp
      (by logspace : ComputableInLogSpace (fun p : ((ℕ × ℕ) × Bool) × WeightedGraphWeightBound =>
        (p.fst.fst.fst, p.snd)) (encProd encMSFReg encWeightedGraphWeightBound)
        (encProd encNat encWeightedGraphWeightBound))).congr_fun fun _ => rfl
  have hcol : ComputableInSpaceWithOutput
      (fun p : ((ℕ × ℕ) × Bool) × WeightedGraphWeightBound =>
        msfColSum p.snd.numVerts p.snd.edges p.fst.fst.fst)
      (encProd encMSFReg encWeightedGraphWeightBound) encNat
      (fun p => (encMSFReg p.fst).length + Nat.log2 (encWeightedGraphWeightBound p.snd).length) :=
    hcol_log.inSpace_context ⟨2, fun p => by
      dsimp only
      have h1 := msfColSum_le_length p.snd.numVerts p.snd.edges p.fst.fst.fst
      have h2 : p.snd.edges.length ≤ (encWeightedEdgeList p.snd.edges).length :=
        length_le_length_encList encRawWeightedEdge p.snd.edges
      have h3 := encWeightedGraphWeightBound_edges_length_le p.snd
      have hnat := length_encNat_le_log2 (h1.trans (h2.trans h3))
      omega⟩
  have hwb_log : ComputableInLogSpace
      (fun p : ((ℕ × ℕ) × Bool) × WeightedGraphWeightBound =>
        (encNat p.snd.weightBound, p.fst.fst.fst))
      (encProd encMSFReg encWeightedGraphWeightBound) (encProd encBits encNat) := by logspace
  have hbOpt : ComputableInSpaceWithOutput
      (fun p : ((ℕ × ℕ) × Bool) × WeightedGraphWeightBound =>
        (encNat p.snd.weightBound)[p.fst.fst.fst]?)
      (encProd encMSFReg encWeightedGraphWeightBound) (encOption encBool)
      (fun p => (encMSFReg p.fst).length + Nat.log2 (encWeightedGraphWeightBound p.snd).length) :=
    ((computableInLogSpace_bitsGetElem?.comp hwb_log).congr_fun fun _ => rfl).inSpace_context
      ⟨2, fun p => by
        dsimp only
        have ho := length_encOption_encBool_le ((encNat p.snd.weightBound)[p.fst.fst.fst]?)
        enc_len [encMSFReg, Function.comp_apply]⟩
  have hbBit := budget_finite (encC := encBool) (fun o : Option Bool => o.getD false) hbOpt
  space [msfWeightLeStep]

private theorem msfWeightList_sum_lt (inst : WeightedGraphWeightBound) :
    let wList := (List.range inst.edges.length).map fun i =>
      if canonicalMSFEdgeSelected inst.numVerts inst.edges i then
        (inst.edges.getD i ⟨0, 0, 0⟩).weight
      else 0
    let steps := 2 * (encWeightedGraphWeightBound inst).length + 1
    wList.sum < 2 ^ steps ∧ inst.weightBound < 2 ^ steps := by
  intro wList steps
  set L0 := (encWeightedGraphWeightBound inst).length
  have hwb_lt : inst.weightBound < 2 ^ steps := by
    have hlen := encWeightedGraphWeightBound_weightBound_length_le inst
    have h1 : inst.weightBound < 2 ^ inst.weightBound.size := Nat.lt_size_self _
    rw [← length_encNat_eq_size] at h1
    exact h1.trans_le (Nat.pow_le_pow_right two_pos (by dsimp only [steps]; omega))
  refine ⟨?_, hwb_lt⟩
  have hbound : ∀ x ∈ wList, x < 2 ^ L0 := by
    intro x hx
    simp only [wList, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    split_ifs
    · have hgetD : inst.edges.getD i ⟨0, 0, 0⟩ = inst.edges[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [hgetD]
      set e := inst.edges[i]
      have h1 : (encNat e.weight).length ≤ (encRawWeightedEdge e).length :=
        encRawWeightedEdge_weight_length_le e
      have h2 : (encRawWeightedEdge e).length ≤ (encWeightedEdgeList inst.edges).length :=
        length_le_encList_of_mem encRawWeightedEdge (List.getElem_mem hi)
      have h3 : (encWeightedEdgeList inst.edges).length ≤ L0 :=
        encWeightedGraphWeightBound_edges_length_le inst
      have hlt := Nat.lt_size_self e.weight
      rw [← length_encNat_eq_size] at hlt
      exact hlt.trans_le (Nat.pow_le_pow_right two_pos (h1.trans (h2.trans h3)))
    · exact Nat.two_pow_pos L0
  have hsum_le : wList.sum ≤ wList.length * 2 ^ L0 := by
    have haux : ∀ l : List ℕ, (∀ x ∈ l, x < 2 ^ L0) → l.sum ≤ l.length * 2 ^ L0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.sum_cons, List.length_cons]
        have ha := hl a (List.mem_cons_self ..)
        have htail := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        rw [Nat.succ_mul]
        omega
    exact haux wList hbound
  have hlen_le : wList.length ≤ L0 := by
    have h1 : wList.length = inst.edges.length := by simp [wList]
    have h2 : inst.edges.length ≤ (encWeightedEdgeList inst.edges).length :=
      length_le_length_encList encRawWeightedEdge inst.edges
    have h3 : (encWeightedEdgeList inst.edges).length ≤ L0 :=
      encWeightedGraphWeightBound_edges_length_le inst
    omega
  calc wList.sum ≤ wList.length * 2 ^ L0 := hsum_le
    _ ≤ L0 * 2 ^ L0 := Nat.mul_le_mul_right _ hlen_le
    _ < 2 ^ L0 * 2 ^ L0 := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos L0)
    _ = 2 ^ (2 * L0) := by rw [← pow_add, two_mul]
    _ < 2 ^ (2 * L0 + 1) := by
        rw [pow_succ]
        have := Nat.two_pow_pos (2 * L0)
        omega

private theorem computableInLogSpace_msfWeightLe :
    ComputableInLogSpace
      (fun inst : WeightedGraphWeightBound =>
        decide (canonicalMSFWeight inst.numVerts inst.edges ≤ inst.weightBound))
      encWeightedGraphWeightBound encBool := by
  let wList (inst : WeightedGraphWeightBound) : List ℕ :=
    (List.range inst.edges.length).map fun i =>
      if canonicalMSFEdgeSelected inst.numVerts inst.edges i then
        (inst.edges.getD i ⟨0, 0, 0⟩).weight
      else 0
  let traj (inst : WeightedGraphWeightBound) (j : ℕ) : (ℕ × ℕ) × Bool :=
    ((j, ((wList inst).map (· % 2 ^ j)).sum / 2 ^ j),
      decide ((wList inst).sum % 2 ^ j ≤ inst.weightBound % 2 ^ j))
  let steps (inst : WeightedGraphWeightBound) : ℕ :=
    2 * (encWeightedGraphWeightBound inst).length + 1
  have hcol_eq (inst : WeightedGraphWeightBound) (j : ℕ) :
      ((wList inst).map fun x => if x.testBit j then 1 else 0).sum =
        msfColSum inst.numVerts inst.edges j := by
    simp only [wList, List.map_map, msfColSum]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    cases canonicalMSFEdgeSelected inst.numVerts inst.edges i <;> simp
  have hloop := ComputableInSpaceWithOutput.loopWith (encA := encWeightedGraphWeightBound)
    (encR := encMSFReg)
    (step := msfWeightLeStep) (init := fun _ => ((0, 0), true))
    (S := fun _ => 0)
    (B := fun inst => 8 * (Nat.log2 (encWeightedGraphWeightBound inst).length + 4))
    traj steps (budget_const ((0, 0), true)) msfWeightLeStep_inSpace
    (fun inst => by simp [traj, Nat.mod_one])
    (fun inst j hj => by
      dsimp only [msfWeightLeStep, traj]
      have hnot : ¬ (2 * (encWeightedGraphWeightBound inst).length + 1 ≤ j) := by
        dsimp only [steps] at hj
        omega
      simp only [hnot, ↓reduceIte]
      have hcb := list_sum_carry_and_bit (wList inst) j
      dsimp only at hcb
      rw [hcol_eq inst j] at hcb
      rw [hcb.1, ← hcb.2]
      congr 1
      congr 1
      rw [encNat_apply, bits_getElem?_getD_eq_testBit,
        Nat.mod_two_pow_succ_testBit (wList inst).sum j,
        Nat.mod_two_pow_succ_testBit inst.weightBound j]
      have h1 : (wList inst).sum % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
      have h2 : inst.weightBound % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
      cases (wList inst).sum.testBit j <;> cases inst.weightBound.testBit j
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, zero_mul,
          add_zero]
      · simp only [bne_iff_ne, ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte,
          Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero]
        exact (decide_eq_true (by omega)).symm
      · simp only [bne_iff_ne, ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte,
          Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero]
        exact (decide_eq_false (by omega)).symm
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.toNat_true, one_mul,
          decide_eq_decide]
        exact Nat.add_le_add_iff_right.symm)
    (fun inst => by simp [msfWeightLeStep, traj, steps])
    (fun inst j hj => by
      have hj_le : j ≤ 2 * (encWeightedGraphWeightBound inst).length + 1 := hj
      have hsz_j : (encNat j).length ≤ Nat.log2 (encWeightedGraphWeightBound inst).length + 3 := by
        rw [length_encNat_eq_size]
        have hlt := Nat.lt_log2_self (n := (encWeightedGraphWeightBound inst).length)
        exact Nat.size_le.mpr (by rw [pow_succ, pow_succ, pow_succ]; omega)
      have hc_le : ((wList inst).map (· % 2 ^ j)).sum / 2 ^ j ≤
          (encWeightedGraphWeightBound inst).length := by
        have h1 := list_sum_mod_two_pow_div_le (wList inst) j
        have hlen : (wList inst).length = inst.edges.length := by simp [wList]
        have h2 : inst.edges.length ≤ (encWeightedEdgeList inst.edges).length :=
          length_le_length_encList encRawWeightedEdge inst.edges
        have h3 := encWeightedGraphWeightBound_edges_length_le inst
        omega
      have hsz_c := length_encNat_le_log2 hc_le
      enc_len [traj, encMSFReg])
  have hres : ComputableInSpaceWithOutput (fun inst => (traj inst (steps inst)).snd)
      encWeightedGraphWeightBound encBool
      (fun inst => Nat.log2 (encWeightedGraphWeightBound inst).length) :=
    (snd' hloop).weaken ⟨40, fun inst => by dsimp only; omega⟩
  refine hres.computableInLogSpace.congr_fun fun inst => ?_
  dsimp only [traj]
  obtain ⟨hsum_lt, hwb_lt⟩ := msfWeightList_sum_lt inst
  rw [Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt hwb_lt]
  rfl

private theorem image_mem_L_of_range_mem_L {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ L enc) (hrange : Set.range enc ∈ L encBits) :
    (enc '' A : Set (List Bool)) ∈ L encBits := by
  classical
  obtain ⟨f, hf, hAf⟩ := hA
  obtain ⟨v, hv, hrv⟩ := hrange
  let dec (x : {w : List Bool // v w = true}) : α := Classical.choose ((hrv x.val).mpr x.property)
  have hdec (x : {w : List Bool // v w = true}) : enc (dec x) = x.val :=
    Classical.choose_spec ((hrv x.val).mpr x.property)
  let F (w : List Bool) : Bool :=
    if h : v w = true then f (dec ⟨w, h⟩) else false
  have htrue : ComputableInLogSpace (F ∘ Subtype.val)
      ((Function.Embedding.subtype (v · = true)).trans encBits) encBool := by
    obtain ⟨t, c, k, S, hS, tm, htm⟩ := hf
    refine ⟨fun x => t (dec x), c, k, S, hS, tm, fun x => ?_⟩
    have hF : (F ∘ Subtype.val) x = f (dec x) := by
      change (if h : v x.val = true then f (dec ⟨x.val, h⟩) else false) = f (dec x)
      rw [dite_eq_left x.property]
    have henc : ((Function.Embedding.subtype (v · = true)).trans encBits) x = enc (dec x) :=
      (hdec x).symm
    dsimp only
    rw [hF, henc]
    exact htm (dec x)
  have hfalse : ComputableInLogSpace (F ∘ Subtype.val)
      ((Function.Embedding.subtype (v · = false)).trans encBits) encBool :=
    ((ComputableInLogSpace.const false).restrict _).congr_fun fun x => by
      change (if h : v x.val = true then f (dec ⟨x.val, h⟩) else false) = false
      have hne : v x.val ≠ true := by rw [x.property]; exact Bool.false_ne_true
      rw [dite_eq_right hne]
  have hF_log : ComputableInLogSpace F encBits encBool :=
    (ComputableInLogSpace.ite_subtype hv htrue hfalse).congr_fun fun w => by
      by_cases hw : v w = true <;> simp [F, hw]
  refine ⟨F, hF_log, fun w => ?_⟩
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hv_a : v (enc a) = true := (hrv (enc a)).mp ⟨a, rfl⟩
    dsimp only [F]
    rw [dite_eq_left hv_a]
    have hda : dec ⟨enc a, hv_a⟩ = a := enc.injective (hdec ⟨enc a, hv_a⟩)
    rw [hda]
    exact (hAf a).mp ha
  · intro hFw
    by_cases hv_w : v w = true
    · dsimp only [F] at hFw
      rw [dite_eq_left hv_w] at hFw
      exact ⟨dec ⟨w, hv_w⟩, (hAf _).mpr hFw, hdec ⟨w, hv_w⟩⟩
    · dsimp only [F] at hFw
      rw [dite_eq_right hv_w] at hFw
      cases hFw

private def validNatBits (w : List Bool) : Bool := w.foldl (fun _ b => b) true

private theorem validNatBits_cons_of_ne_nil (b : Bool) {w : List Bool} (hw : w ≠ []) :
    validNatBits (b :: w) = validNatBits w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons c u => simp [validNatBits]

private theorem validNatBits_eq_true_iff (w : List Bool) :
    validNatBits w = true ↔ w ∈ Set.range encNat := by
  constructor
  · intro hw
    induction w with
    | nil => exact ⟨0, rfl⟩
    | cons b rest ih =>
      cases rest with
      | nil =>
        have hb : b = true := by simpa [validNatBits] using hw
        subst hb; exact ⟨1, rfl⟩
      | cons c u =>
        have hrest : validNatBits (c :: u) = true := by
          simpa [validNatBits_cons_of_ne_nil b (List.cons_ne_nil c u)] using hw
        obtain ⟨m, hm⟩ := ih hrest
        have hm0 : m ≠ 0 := by
          rintro rfl; simp [encNat_apply] at hm
        refine ⟨Nat.bit b m, ?_⟩
        rw [encNat_apply, Nat.bits_append_bit m b (fun h0 => absurd h0 hm0)]
        simpa [encNat_apply] using hm
  · rintro ⟨n, rfl⟩
    induction n using Nat.binaryRec' with
    | zero => rfl
    | bit b m h ih =>
      rw [encNat_apply, Nat.bits_append_bit m b h]
      by_cases hm : m = 0
      · subst hm
        have hb : b = true := h rfl
        subst hb; rfl
      · have hne : m.bits ≠ [] := by
          intro he
          have : m = 0 := encNat.injective (by simpa [encNat_apply] using he)
          exact hm this
        rw [validNatBits_cons_of_ne_nil b hne]
        exact ih

private theorem range_encNat_mem_L : Set.range encNat ∈ L encBits :=
  ⟨validNatBits, ComputableInLogSpace.bitsFoldl (fun _ b => b) true,
    fun w => (validNatBits_eq_true_iff w).symm⟩

private def hasFrameStep (q : Fin 3) (b : Bool) : Fin 3 :=
  match q.val with
  | 0 => if b then 1 else 2
  | 1 => 0
  | _ => 2

private def hasFrame (w : List Bool) : Bool := decide (w.foldl hasFrameStep 0 = 2)

private theorem foldl_hasFrameStep_two (w : List Bool) : w.foldl hasFrameStep 2 = 2 := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem hasFrame_eq_true_iff (w : List Bool) :
    hasFrame w = true ↔ w = delimit (undelimit w) ++ dropDelimited w := by
  suffices h : ∀ n (w : List Bool), w.length ≤ n →
      (w.foldl hasFrameStep 0 = 2 ↔ w = delimit (undelimit w) ++ dropDelimited w) by
    simpa [hasFrame] using h w.length w le_rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    cases w with
    | nil => simp [MultiTapeTM.delimit, undelimit, dropDelimited]
    | cons _ _ => simp at hw
  | succ n ih =>
    intro w hw
    match w with
    | [] => simp [MultiTapeTM.delimit, undelimit, dropDelimited]
    | false :: v =>
      simp only [List.foldl_cons, hasFrameStep, Fin.val_zero, Bool.false_eq_true, ↓reduceIte,
        foldl_hasFrameStep_two, undelimit, dropDelimited, delimit_nil, List.singleton_append]
    | [true] =>
      simp [hasFrameStep, MultiTapeTM.delimit, undelimit, dropDelimited]
    | true :: b :: v =>
      have hv : v.length ≤ n := by simp at hw; omega
      have hstep : (true :: b :: v).foldl hasFrameStep 0 = v.foldl hasFrameStep 0 := rfl
      rw [hstep, ih v hv]
      simp [undelimit, dropDelimited, delimit_cons]

private theorem computableInLogSpace_hasFrame :
    ComputableInLogSpace hasFrame encBits encBool :=
  ComputableInLogSpace.of_foldl_bool (0 : Fin 3) hasFrameStep (fun q => decide (q = 2))
    fun _ => rfl

private theorem range_encProd_mem_L {α β : Type} {e₁ : α ↪ List Bool} {e₂ : β ↪ List Bool}
    (h₁ : Set.range e₁ ∈ L encBits) (h₂ : Set.range e₂ ∈ L encBits) :
    Set.range (encProd e₁ e₂) ∈ L encBits := by
  obtain ⟨v₁, hv₁, hrv₁⟩ := h₁
  obtain ⟨v₂, hv₂, hrv₂⟩ := h₂
  have hdrop : ComputableInLogSpace dropDelimited encBits encBits :=
    ComputableInLogSpace.of_dropDelimited fun _ => rfl
  refine ⟨fun w => hasFrame w && v₁ (undelimit w) && v₂ (dropDelimited w),
    ComputableInLogSpace.bool_and
      (ComputableInLogSpace.bool_and computableInLogSpace_hasFrame
        (hv₁.comp ComputableInLogSpace.undelimit))
      (hv₂.comp hdrop), fun w => ?_⟩
  simp only [Bool.and_eq_true, hasFrame_eq_true_iff, ← hrv₁, ← hrv₂]
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨⟨by simp, ⟨a, by simp⟩⟩, ⟨b, by simp⟩⟩
  · rintro ⟨⟨hfr, ⟨a, ha⟩⟩, ⟨b, hb⟩⟩
    exact ⟨(a, b), by rw [encProd_apply, ha, hb, ← hfr]⟩

private def framedListStep (q : Fin 3) (b : Bool) : Fin 3 :=
  match q.val with
  | 0 => if b then 1 else 0
  | 1 => 2
  | _ => if b then 1 else 0

private def isFramedList (w : List Bool) : Bool := decide (w.foldl framedListStep 0 = 0)

private theorem foldl_framedListStep_two_eq_zero {w : List Bool} (hw : w ≠ []) :
    w.foldl framedListStep 2 = w.foldl framedListStep 0 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w => cases b <;> rfl

private theorem foldl_framedListStep_frame_append (u v : List Bool) :
    (delimit u ++ v).foldl framedListStep 0 = v.foldl framedListStep 0 := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    have hstep : (delimit (b :: u) ++ v).foldl framedListStep 0 =
        (delimit u ++ v).foldl framedListStep 2 := rfl
    rw [hstep, foldl_framedListStep_two_eq_zero (by simp), ih]

private theorem framedList_step_decomp : ∀ n (w : List Bool) (q : Fin 3),
    w.length ≤ n → (q = 0 ∨ q = 2) → w.foldl framedListStep q = 0 →
      (w = [] ∧ q = 0) ∨
        (hasFrame w = true ∧ (dropDelimited w).foldl framedListStep 0 = 0 ∧
          (dropDelimited w).length < w.length) := by
  intro n
  induction n with
  | zero =>
    intro w q hw _ hfold
    cases w with
    | nil => exact Or.inl ⟨rfl, hfold⟩
    | cons _ _ => simp at hw
  | succ n ih =>
    intro w q hw hq hfold
    match w with
    | [] => exact Or.inl ⟨rfl, hfold⟩
    | false :: v =>
      right
      have h0 : v.foldl framedListStep 0 = 0 := by
        rcases hq with rfl | rfl <;> exact hfold
      refine ⟨by simp [hasFrame, hasFrameStep, foldl_hasFrameStep_two], h0, by simp [dropDelimited]⟩
    | [true] =>
      exfalso
      rcases hq with rfl | rfl <;> exact absurd hfold (by decide)
    | true :: b :: v =>
      have hv : v.length ≤ n := by simp at hw; omega
      have hfold2 : v.foldl framedListStep 2 = 0 := by
        rcases hq with rfl | rfl <;> exact hfold
      rcases ih v 2 hv (Or.inr rfl) hfold2 with ⟨_, h20⟩ | ⟨hfr, hdrop, hlt⟩
      · exact absurd h20 (by decide)
      · right
        refine ⟨?_, by simpa [dropDelimited] using hdrop, by simp [dropDelimited]; omega⟩
        change decide ((true :: b :: v).foldl hasFrameStep 0 = 2) = true
        exact hfr

private theorem isFramedList_eq_true_iff (w : List Bool) :
    isFramedList w = true ↔ w ∈ Set.range (encList encBits) := by
  constructor
  · intro hw
    have hfold : w.foldl framedListStep 0 = 0 := of_decide_eq_true hw
    suffices h : ∀ n (w : List Bool), w.length ≤ n →
        w.foldl framedListStep 0 = 0 → w ∈ Set.range (encList encBits) from
      h w.length w le_rfl hfold
    intro n
    induction n with
    | zero =>
      intro w hlen _
      cases w with
      | nil => exact ⟨[], rfl⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro w hlen hfold
      rcases framedList_step_decomp w.length w 0 le_rfl (Or.inl rfl) hfold with
        ⟨rfl, _⟩ | ⟨hfr, hdrop, hlt⟩
      · exact ⟨[], rfl⟩
      · obtain ⟨us, hus⟩ := ih (dropDelimited w) (by omega) hdrop
        refine ⟨undelimit w :: us, ?_⟩
        rw [encList_cons, encBits_apply, hus]
        exact ((hasFrame_eq_true_iff w).mp hfr).symm
  · rintro ⟨us, rfl⟩
    simp only [isFramedList, decide_eq_true_eq]
    induction us with
    | nil => rfl
    | cons u us ih =>
      rw [encList_cons, encBits_apply, foldl_framedListStep_frame_append, ih]

private theorem range_encList_encBits_mem_L : Set.range (encList encBits) ∈ L encBits :=
  ⟨isFramedList,
    ComputableInLogSpace.of_foldl_bool (0 : Fin 3) framedListStep (fun q => decide (q = 0))
      fun _ => rfl,
    fun w => (isFramedList_eq_true_iff w).symm⟩

private theorem range_encList_mem_L {α : Type} {e : α ↪ List Bool}
    (he : Set.range e ∈ L encBits) : Set.range (encList e) ∈ L encBits := by
  classical
  obtain ⟨v, hv, hrv⟩ := he
  let S : Set (List (List Bool)) := {us | ∀ u ∈ us, u ∈ Set.range e}
  have hS : S ∈ L (encList encBits) := by
    have hmN : ComputableInLogSpace (fun us : List (List Bool) => us.length)
        (encList encBits) encNat :=
      ComputableInLogSpace.listLength.unaryToBinary_inSpace.computableInLogSpace
    have hm_poly : PolyBounded (fun us : List (List Bool) => (encList encBits us).length)
        (fun us : List (List Bool) => us.length) :=
      PolyBounded.of_forall_le 1 1 fun us => by
        rw [pow_one]
        have := length_le_length_encList encBits us; omega
    have hget := (computableInLogSpace_listGetElem?_nat encBits).comp
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.snd encNat (encList encBits))
        (ComputableInLogSpace.fst encNat (encList encBits)))
    have hvi := hv.comp ((ComputableInLogSpace.optionGetD []).comp hget)
    have hall := (ComputableInLogSpace.bitsAll _root_.id).comp
      (computableInLogSpace_mapRangeBool hmN hm_poly hvi)
    refine ⟨fun us => ((List.range us.length).map fun i => v (us[i]?.getD [])).all _root_.id,
      hall, fun us => ?_⟩
    simp only [S, Set.mem_ofPred_eq, List.all_eq_true, List.mem_map, List.mem_range,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, id_eq]
    constructor
    · intro h i hi
      rw [List.getElem?_eq_getElem hi, Option.getD_some]
      exact (hrv _).mp (h _ (List.getElem_mem hi))
    · intro h u hu
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      have hi' := h i hi
      rw [List.getElem?_eq_getElem hi, Option.getD_some] at hi'
      exact (hrv _).mpr hi'
  have himg := image_mem_L_of_range_mem_L hS range_encList_encBits_mem_L
  have heq : encList encBits '' S = Set.range (encList e) := by
    ext w
    constructor
    · rintro ⟨us, hus, rfl⟩
      suffices ∀ (l : List (List Bool)), (∀ u ∈ l, ∃ a : α, e a = u) →
          ∃ xs : List α, xs.map e = l by
        obtain ⟨xs, rfl⟩ := this us hus
        exact ⟨xs, encList_eq_encList_bits_map e xs⟩
      intro l hl
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons u l ih =>
        obtain ⟨a, ha⟩ := hl u (List.mem_cons_self ..)
        obtain ⟨xs, hxs⟩ := ih fun u' hu' => hl u' (List.mem_cons_of_mem _ hu')
        exact ⟨a :: xs, by simp [ha, hxs]⟩
    · rintro ⟨xs, rfl⟩
      refine ⟨xs.map e, fun u hu => ?_, (encList_eq_encList_bits_map e xs).symm⟩
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
      exact ⟨a, rfl⟩
  rwa [heq] at himg

private theorem range_comp_mem_L_of_surjective {α β : Type*} {f : α → β} {e : β → List Bool}
    (hf : Function.Surjective f) (he : Set.range e ∈ L encBits) :
    Set.range (e ∘ f) ∈ L encBits := by
  rwa [Set.range_comp, hf.range_eq, Set.image_univ]

private theorem range_encRawWeightedEdge_mem_L :
    Set.range encRawWeightedEdge ∈ L encBits :=
  range_comp_mem_L_of_surjective
    (f := fun e : RawWeightedEdge => (e.u, e.v, e.weight))
    (fun ⟨u, v, w⟩ => ⟨⟨u, v, w⟩, rfl⟩)
    (range_encProd_mem_L range_encNat_mem_L
      (range_encProd_mem_L range_encNat_mem_L range_encNat_mem_L))

private theorem range_encWeightedGraphTriple_mem_L :
    Set.range (encProd encNat (encProd encWeightedEdgeList encNat)) ∈ L encBits :=
  range_encProd_mem_L range_encNat_mem_L
    (range_encProd_mem_L (range_encList_mem_L range_encRawWeightedEdge_mem_L)
      range_encNat_mem_L)

private theorem range_encWeightedGraphEdgeQuery_mem_L :
    Set.range encWeightedGraphEdgeQuery ∈ L encBits :=
  range_comp_mem_L_of_surjective
    (f := fun q : WeightedGraphEdgeQuery => (q.numVerts, q.edges, q.queryIdx))
    (fun ⟨n, es, i⟩ => ⟨⟨n, es, i⟩, rfl⟩) range_encWeightedGraphTriple_mem_L

private theorem range_encWeightedGraphWeightBound_mem_L :
    Set.range encWeightedGraphWeightBound ∈ L encBits :=
  range_comp_mem_L_of_surjective
    (f := fun q : WeightedGraphWeightBound => (q.numVerts, q.edges, q.weightBound))
    (fun ⟨n, es, b⟩ => ⟨⟨n, es, b⟩, rfl⟩) range_encWeightedGraphTriple_mem_L

end LogSpaceMSF

/-- **Deterministic `FL` MSF search** ([Reingold2008]; [NisanTaShma1995]): computing the exact
`edges.length`-bit indicator mask of the canonical minimum spanning forest is computable in
deterministic logarithmic space on `MultiTapeTM`. -/
theorem computableInLogSpace_canonicalMSFMask :
    ComputableInLogSpace
      (fun G : RawWeightedMultigraph => canonicalMSFMask G.numVerts G.edges)
      encWeightedMultigraph
      encBits := by
  have hmU : ComputableInLogSpace (fun G : RawWeightedMultigraph => G.edges.length)
      encWeightedMultigraph encUnary :=
    ComputableInLogSpace.listLength.comp encWeightedMultigraph_edges_logSpace
  have hmN : ComputableInLogSpace (fun G : RawWeightedMultigraph => G.edges.length)
      encWeightedMultigraph encNat :=
    hmU.unaryToBinary_inSpace.computableInLogSpace
  have hm_poly : PolyBounded (fun G => (encWeightedMultigraph G).length)
      (fun G : RawWeightedMultigraph => G.edges.length) :=
    PolyBounded.of_forall_le 1 1 fun G => by
      have h1 : G.edges.length ≤ (encWeightedEdgeList G.edges).length :=
        length_le_length_encList encRawWeightedEdge G.edges
      have h2 := encWeightedMultigraph_edges_length_le G
      simp; omega
  have htoQ : ComputableInLogSpace
      (fun p : ℕ × RawWeightedMultigraph =>
        WeightedGraphEdgeQuery.mk p.snd.numVerts p.snd.edges p.fst)
      (encProd encNat encWeightedMultigraph) encWeightedGraphEdgeQuery :=
    (by logspace : ComputableInLogSpace (fun p : ℕ × RawWeightedMultigraph =>
      (p.2.numVerts, p.2.edges, p.1)) (encProd encNat encWeightedMultigraph)
      (encProd encNat (encProd encWeightedEdgeList encNat))).congr fun _ => rfl
  have hsel : ComputableInLogSpace
      (fun p : ℕ × RawWeightedMultigraph =>
        canonicalMSFEdgeSelected p.snd.numVerts p.snd.edges p.fst)
      (encProd encNat encWeightedMultigraph) encBool :=
    computableInLogSpace_canonicalMSFEdgeSelected.comp htoQ
  exact computableInLogSpace_mapRangeBool hmN hm_poly hsel

/-- **`L` decision membership for MSF edge-membership** [Reingold2008]. -/
theorem MinSpanningForestEdgeMem_mem_L :
    MinSpanningForestEdgeMem ∈ L encWeightedGraphEdgeQuery :=
  ⟨fun q => canonicalMSFEdgeSelected q.numVerts q.edges q.queryIdx,
    computableInLogSpace_canonicalMSFEdgeSelected, fun _ => Iff.rfl⟩

/-- **`L` decision membership for MSF total-weight threshold** [Reingold2008]. -/
theorem MinSpanningForestWeightLe_mem_L :
    MinSpanningForestWeightLe ∈ L encWeightedGraphWeightBound :=
  ⟨fun inst => decide (canonicalMSFWeight inst.numVerts inst.edges ≤ inst.weightBound),
    computableInLogSpace_msfWeightLe, fun inst => by simp [MinSpanningForestWeightLe]⟩

private theorem L_subset_LogspaceUniformNC_two : L encBits ⊆ LogspaceUniformNC 2 := by
  intro A hA
  obtain ⟨k, State, _, ntm, c, h⟩ := L_subset_NL hA
  exact mem_LogspaceUniformNC_two_of_recognizesInSpace h.recognizesInSpace

/-- **`L`-uniform `NC²` decision membership for encoded MSF edge-membership** [Reingold2008]
[Borodin1977]. -/
theorem MinSpanningForestEdgeMem_image_mem_LUniformNC_two :
    (encWeightedGraphEdgeQuery '' MinSpanningForestEdgeMem : Language Bool) ∈
      LogspaceUniformNC 2 :=
  L_subset_LogspaceUniformNC_two
    (image_mem_L_of_range_mem_L MinSpanningForestEdgeMem_mem_L
      range_encWeightedGraphEdgeQuery_mem_L)

/-- **`L`-uniform `NC²` decision membership for encoded MSF total-weight threshold** [Reingold2008]
[Borodin1977]. -/
theorem MinSpanningForestWeightLe_image_mem_LUniformNC_two :
    (encWeightedGraphWeightBound '' MinSpanningForestWeightLe : Language Bool) ∈
      LogspaceUniformNC 2 :=
  L_subset_LogspaceUniformNC_two
    (image_mem_L_of_range_mem_L MinSpanningForestWeightLe_mem_L
      range_encWeightedGraphWeightBound_mem_L)

/-! ### Part 3: Synchronous `CREW` PRAM, Brent Scheduling, `WordRAM` Compiler & Pointer-Jumping -/

/-- Elementary synchronous `CREW` PRAM word operation reading at most four shared-memory cells in
`[0, M)` from the stage's read-only memory snapshot. -/
inductive CREWOp (M : ℕ) where
  /-- Write a constant word `val`. -/
  | const (val : ℕ)
  /-- Copy shared memory cell `src`. -/
  | copy (src : Fin M)
  /-- Apply a `Cslib.WordRAM.BinOp` to shared cells `src₁` and `src₂`. -/
  | bin (f : BinOp) (src₁ src₂ : Fin M)
  /-- Bounds-checked indirect pointer jump: read `idx := mem[ptr]`, then read `mem[idx]` if
  `idx < M`, else `0`. -/
  | loadIndirect (ptr : Fin M)
  /-- Conditional selection: if `mem[condL] < mem[condR]` (`isLt = true`) or
  `mem[condL] = mem[condR]` (`isLt = false`), read `mem[thenSrc]`, else `mem[elseSrc]`. -/
  | condSelect (condL condR : Fin M) (isLt : Bool) (thenSrc elseSrc : Fin M)
  deriving DecidableEq, Repr

/-- Evaluate a `CREWOp M` on a read-only shared memory snapshot `mem : ℕ → ℕ`. -/
@[expose] def CREWOp.eval {M : ℕ} (mem : ℕ → ℕ) : CREWOp M → ℕ
  | .const v => v
  | .copy src => mem src.val
  | .bin f s₁ s₂ => f.eval (mem s₁.val) (mem s₂.val)
  | .loadIndirect ptr => if mem ptr.val < M then mem (mem ptr.val) else 0
  | .condSelect cL cR isLt tS eS =>
    let cond := if isLt then decide (mem cL.val < mem cR.val) else decide (mem cL.val = mem cR.val)
    if cond then mem tS.val else mem eS.val

/-- Word-width non-overflow condition for `CREWOp M` at word width `w`. -/
@[expose] def CREWOp.FitsOn {M : ℕ} (w : ℕ) (mem : ℕ → ℕ) : CREWOp M → Prop
  | .const v => Fits w v
  | .copy _ => True
  | .bin f s₁ s₂ => Fits w (f.eval (mem s₁.val) (mem s₂.val))
  | .loadIndirect _ => True
  | .condSelect _ _ _ _ _ => True

private theorem CREWOp.eval_congr {M : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ a, a < M → mem₁ a = mem₂ a) (op : CREWOp M) :
    op.eval mem₁ = op.eval mem₂ := by
  cases op with
  | const v => rfl
  | copy s => exact h s.val s.isLt
  | bin f s₁ s₂ => simp only [CREWOp.eval, h s₁.val s₁.isLt, h s₂.val s₂.isLt]
  | loadIndirect ptr =>
    dsimp only [CREWOp.eval]
    rw [h ptr.val ptr.isLt]
    split_ifs with hlt
    · exact h (mem₂ ptr.val) hlt
    · rfl
  | condSelect cL cR isLt tS eS =>
    simp only [CREWOp.eval, h cL.val cL.isLt, h cR.val cR.isLt, h tS.val tS.isLt, h eS.val eS.isLt]

private theorem CREWOp.fitsOn_congr {M w : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ a, a < M → mem₁ a = mem₂ a) {op : CREWOp M} :
    op.FitsOn w mem₁ ↔ op.FitsOn w mem₂ := by
  cases op with
  | const _ | copy _ | loadIndirect _ | condSelect _ _ _ _ _ => exact Iff.rfl
  | bin f s₁ s₂ => simp only [CREWOp.FitsOn, h s₁.val s₁.isLt, h s₂.val s₂.isLt]

private theorem CREWOp.fits_eval {M w : ℕ} {mem : ℕ → ℕ}
    (hmem : ∀ a, a < M → Fits w (mem a)) {op : CREWOp M} (hop : op.FitsOn w mem) :
    Fits w (op.eval mem) := by
  cases op with
  | const v => exact hop
  | copy s => exact hmem s.val s.isLt
  | bin f s₁ s₂ => exact hop
  | loadIndirect ptr =>
    dsimp only [CREWOp.eval]
    split_ifs with hlt
    · exact hmem (mem ptr.val) hlt
    · exact fits_zero w
  | condSelect cL cR isLt tS eS =>
    dsimp only [CREWOp.eval]
    split_ifs <;> first | exact hmem tS.val tS.isLt | exact hmem eS.val eS.isLt

/-- Synchronous write-conflict-free `CREW` stage descriptor over `M` shared words and `P`
processors. Activation flags (`active`), write targets (`writeAddr`), and instructions (`op`) are
static (data-independent): `CREWOp` supports one-level indirect reads (`loadIndirect`) and value
muxing (`condSelect`), but not indirect writes or runtime-conditional writes. Word-width
non-overflow is enforced per reachable state along a schedule (`CREWScheduleFits`) rather than
universally across all `w`-bit memories, so `.bin .add`, `.bin .mul`, and `.bin .shiftLeft` are
genuinely inhabitable on active processors. -/
structure CREWStage (P M : ℕ) where
  /-- Whether processor `p` is active in this stage. -/
  active : Fin P → Bool
  /-- Target shared-memory cell written by processor `p` when active. -/
  writeAddr : Fin P → Fin M
  /-- Elementary `CREW` operation evaluated by processor `p` on the pre-stage memory snapshot. -/
  op : Fin P → CREWOp M
  /-- Write-conflict freedom (`CREW`): distinct active processors target distinct cells. -/
  disjoint_writes : ∀ p₁ p₂ : Fin P,
    active p₁ = true → active p₂ = true → writeAddr p₁ = writeAddr p₂ → p₁ = p₂

/-- Single-stage synchronous `CREW` memory transition: active processors commit their evaluated
words simultaneously while unwritten cells are preserved. -/
@[expose] def crewStageMem {P M : ℕ} (stage : CREWStage P M) (mem : ℕ → ℕ) (a : ℕ) : ℕ :=
  match (List.finRange P).find? fun p => stage.active p && decide ((stage.writeAddr p).val = a) with
  | some p => (stage.op p).eval mem
  | none => mem a

private theorem crewStageMem_write {P M : ℕ} (stage : CREWStage P M) (mem : ℕ → ℕ)
    {p : Fin P} (hp : stage.active p = true) :
    crewStageMem stage mem (stage.writeAddr p).val = (stage.op p).eval mem := by
  dsimp only [crewStageMem]
  cases hf : (List.finRange P).find?
      (fun q => stage.active q && decide ((stage.writeAddr q).val = (stage.writeAddr p).val)) with
  | none =>
    have hnone := List.find?_eq_none.mp hf p (List.mem_finRange p)
    simp only [hp, decide_true, Bool.and_self] at hnone
    exact absurd trivial hnone
  | some q =>
    have hq := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    have hqp : q = p := stage.disjoint_writes q p hq.1 hp (Fin.ext hq.2)
    subst hqp
    rfl

private theorem crewStageMem_unwritten {P M : ℕ} (stage : CREWStage P M) (mem : ℕ → ℕ)
    {a : ℕ} (h : ∀ p : Fin P, stage.active p = true → (stage.writeAddr p).val ≠ a) :
    crewStageMem stage mem a = mem a := by
  dsimp only [crewStageMem]
  have hnone : ((List.finRange P).find? fun p =>
      stage.active p && decide ((stage.writeAddr p).val = a)) = none := by
    rw [List.find?_eq_none]
    intro p _
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    exact h p
  rw [hnone]

private theorem crewStageMem_fits {P M w : ℕ} (stage : CREWStage P M) {mem : ℕ → ℕ}
    (hmem : ∀ a, a < M → Fits w (mem a))
    (hfits : ∀ p : Fin P, stage.active p = true → (stage.op p).FitsOn w mem) :
    ∀ a, a < M → Fits w (crewStageMem stage mem a) := by
  intro a ha
  dsimp only [crewStageMem]
  cases hf : (List.finRange P).find?
      (fun p => stage.active p && decide ((stage.writeAddr p).val = a)) with
  | none => exact hmem a ha
  | some p =>
    have hp := List.find?_some hf
    rw [Bool.and_eq_true] at hp
    exact CREWOp.fits_eval hmem (hfits p hp.1)

/-- Shared-memory state after executing stages `0, …, k - 1` of a synchronous `CREW` schedule
`sched` starting from `mem`. -/
@[expose] def crewRunMemPrefix {P M T : ℕ} (sched : Fin T → CREWStage P M) (mem : ℕ → ℕ)
    (k : ℕ) : ℕ → ℕ :=
  ((List.finRange T).take k).foldl (fun acc t => crewStageMem (sched t) acc) mem

/-- Reachable-state word-width non-overflow condition for a `T`-stage `CREW` schedule `sched`
starting from `mem₀` at word width `w`: every active processor in every stage `t : Fin T`
satisfies `CREWOp.FitsOn w` on the reachable memory state `crewRunMemPrefix sched mem₀ t.val`. -/
@[expose] def CREWScheduleFits {P M T : ℕ} (sched : Fin T → CREWStage P M) (w : ℕ)
    (mem₀ : ℕ → ℕ) : Prop :=
  ∀ (t : Fin T) (p : Fin P), (sched t).active p = true →
    ((sched t).op p).FitsOn w (crewRunMemPrefix sched mem₀ t.val)

/-- Multi-stage synchronous `CREW` memory transition over `T` stages `0, …, T - 1`. -/
@[expose] def crewRunMem {P M T : ℕ} (sched : Fin T → CREWStage P M) (mem : ℕ → ℕ) : ℕ → ℕ :=
  (List.finRange T).foldl (fun acc t => crewStageMem (sched t) acc) mem

/-- Number of active processors in a single `CREW` stage. -/
@[expose] def crewStageWork {P M : ℕ} (stage : CREWStage P M) : ℕ :=
  ((List.finRange P).filter fun p => stage.active p).length

/-- Total active work `W` across all `T` stages of a `CREW` schedule. -/
@[expose] def crewActiveWork {P M T : ℕ} (sched : Fin T → CREWStage P M) : ℕ :=
  ((List.finRange T).map fun t => crewStageWork (sched t)).sum

/-- Active `(stage, processor)` tasks of a `CREW` schedule, forming a unit-time precedence DAG of
size `crewActiveWork sched` and span at most `T`. -/
abbrev ActiveTask {P M T : ℕ} (sched : Fin T → CREWStage P M) : Type :=
  {tp : Fin T × Fin P // (sched tp.fst).active tp.snd = true}

/-- Synchronous stage-barrier precedence relation on `ActiveTask sched`: every active task in
stage `t₁` precedes every active task in stage `t₂` for `t₁ < t₂`. -/
@[expose] def crewPrec {P M T : ℕ} (sched : Fin T → CREWStage P M)
    (x y : ActiveTask sched) : Prop :=
  x.val.fst < y.val.fst

private theorem card_activeTask {P M T : ℕ} (sched : Fin T → CREWStage P M) :
    Fintype.card (ActiveTask sched) = crewActiveWork sched := by
  have h1 : Fintype.card (ActiveTask sched) =
      (Finset.univ.filter fun tp : Fin T × Fin P => (sched tp.fst).active tp.snd = true).card :=
    Fintype.card_subtype _
  have h2 : (Finset.univ.filter fun tp : Fin T × Fin P =>
        (sched tp.fst).active tp.snd = true).card =
      ∑ t : Fin T, (Finset.univ.filter fun p : Fin P => (sched t).active p = true).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.card_filter]
  have h3 : ∀ t : Fin T,
      (Finset.univ.filter fun p : Fin P => (sched t).active p = true).card =
        crewStageWork (sched t) := fun t => by
    have hnd : ((List.finRange P).filter fun p => (sched t).active p).Nodup :=
      (List.nodup_finRange P).filter _
    rw [crewStageWork, ← List.toFinset_card_of_nodup hnd]
    congr 1
    ext p
    simp
  rw [h1, h2]
  simp only [h3, crewActiveWork, Fin.sum_univ_def]

private theorem span_crewPrec_le {P M T : ℕ} (sched : Fin T → CREWStage P M) :
    span (crewPrec sched) (fun _ => 1) ≤ (T : ℕ∞) :=
  span_unit_le_of_rank (fun x : ActiveTask sched => x.val.fst) (fun _ _ h => h)

/-- **Brent greedy makespan bound for `CREW` schedules** ([Brent1974], Lemma 2; [CLRS2009],
Theorem 27.1): any greedy `p`-processor schedule of the active-task DAG of `sched` completes within
`crewActiveWork sched / p + T` parallel steps. -/
theorem greedy_makespan_le_of_crewSchedule {P M T p : ℕ}
    (sched : Fin T → CREWStage P M) (hp : 0 < p) {s : ActiveTask sched → ℕ}
    (hg : IsGreedy p (crewPrec sched) (fun _ => 1) s) :
    makespan (fun _ => 1) s ≤ crewActiveWork sched / p + T := by
  have h := hg.makespan_le_card_div_add_span hp
  rw [card_activeTask] at h
  have hle : (makespan (fun _ => 1) s : ℕ∞) ≤ (crewActiveWork sched / p : ℕ) + (T : ℕ∞) :=
    h.trans (add_le_add_right (span_crewPrec_le sched) _)
  exact_mod_cast hle

/-- **Brent's scheduling lemma for `CREW` schedules** ([Brent1974], Lemma 2): for every processor
count `p ≥ 1`, the active-task DAG of `sched` admits a feasible `p`-processor schedule satisfying
`p * makespan ≤ crewActiveWork sched + (p - 1) * T`. -/
theorem exists_brentSchedule_of_crewSchedule {P M T p : ℕ}
    (sched : Fin T → CREWStage P M) (hp : 0 < p) :
    ∃ s : ActiveTask sched → ℕ,
      IsFeasible p (crewPrec sched) (fun _ => 1) s ∧
      p * makespan (fun _ => 1) s ≤ crewActiveWork sched + (p - 1) * T := by
  simpa only [card_activeTask] using exists_isFeasible_mul_makespan_le_of_rank
    (prec := crewPrec sched) p hp (fun x : ActiveTask sched => x.val.fst) (fun _ _ h => h)

/-- Shared-memory representation invariant: cells `[0, M)` of `WordRAM.Data 12` hold `w`-bit
words. -/
@[expose] def MemRepresents (M w : ℕ) (d : Data 12) : Prop :=
  ∀ a : ℕ, a < M → Fits w (d.mem a)

private def rAddr : Fin 12 := 0
private def rVal : Fin 12 := 1
private def rX : Fin 12 := 2
private def rY : Fin 12 := 3

private def compileCREWOp {M : ℕ} : CREWOp M → Code Basis.standard 12
  | .const v => .op (.const rVal v)
  | .copy src => .seq (.op (.const rAddr src.val)) (.op (.load rVal rAddr))
  | .bin f s₁ s₂ =>
    .seq (.op (.const rAddr s₁.val))
      (.seq (.op (.load rX rAddr))
        (.seq (.op (.const rAddr s₂.val))
          (.seq (.op (.load rY rAddr)) (.op (.bin f rVal rX rY)))))
  | .loadIndirect ptr =>
    .seq (.op (.const rAddr ptr.val))
      (.seq (.op (.load rX rAddr))
        (.seq (.op (.const rY M))
          (.branch (.lt rX rY) (.op (.load rVal rX)) (.op (.const rVal 0)))))
  | .condSelect cL cR isLt tS eS =>
    .seq (.op (.const rAddr cL.val))
      (.seq (.op (.load rX rAddr))
        (.seq (.op (.const rAddr cR.val))
          (.seq (.op (.load rY rAddr))
            (.branch (if isLt then .lt rX rY else .eq rX rY)
              (.seq (.op (.const rAddr tS.val)) (.op (.load rVal rAddr)))
              (.seq (.op (.const rAddr eS.val)) (.op (.load rVal rAddr)))))))

private theorem isRandFree_compileCREWOp {M : ℕ} (op : CREWOp M) :
    (compileCREWOp op).IsRandFree := by
  cases op <;> simp [compileCREWOp, Code.IsRandFree]

private theorem execWithin_loadVal {M w : ℕ} (hM : Fits w M) (src : Fin M) (d : Data 12) :
    ∃ d' : Data 12,
      ExecWithin w (Code.seq (B := Basis.standard) (.op (.const rAddr src.val))
        (.op (.load rVal rAddr))) d d' 2 ∧
      d'.mem = d.mem ∧ d'.regs rVal = d.mem src.val := by
  have hs : Fits w src.val := src.isLt.trans hM
  let d₁ := d.set rAddr src.val
  refine ⟨d₁.set rVal (d₁.mem (d₁.regs rAddr)),
    ExecWithin.seq (ExecWithin.const hs) ExecWithin.load, rfl, ?_⟩
  simp [d₁, Data.set]

private theorem execWithin_loadReg_seq {M w k : ℕ} (hM : Fits w M) (rDst : Fin 12)
    (src : Fin M) (rest : Code Basis.standard 12) {d : Data 12} {P : Data 12 → Prop}
    (hrest : ∀ d₂ : Data 12, d₂.mem = d.mem → d₂.regs rDst = d.mem src.val →
      (∀ r, r ≠ rAddr → r ≠ rDst → d₂.regs r = d.regs r) →
      ∃ d', ExecWithin w rest d₂ d' k ∧ P d') :
    ∃ d', ExecWithin w
      (.seq (.op (.const rAddr src.val)) (.seq (.op (.load rDst rAddr)) rest))
      d d' (2 + k) ∧ P d' := by
  let d₁ := d.set rAddr src.val
  let d₂ := d₁.set rDst (d₁.mem (d₁.regs rAddr))
  have hdst : d₂.regs rDst = d.mem src.val := by simp [d₂, d₁, Data.set]
  have hoth : ∀ r, r ≠ rAddr → r ≠ rDst → d₂.regs r = d.regs r := fun r hra hrd => by
    simp [d₂, d₁, Data.set, Function.update_of_ne hrd, Function.update_of_ne hra]
  obtain ⟨d', hex, hP⟩ := hrest d₂ rfl hdst hoth
  exact ⟨d', (ExecWithin.seq (ExecWithin.const (src.isLt.trans hM))
    (ExecWithin.seq ExecWithin.load hex)).mono (by omega), hP⟩

private theorem execWithin_loadPair_seq {M w k : ℕ} (hM : Fits w M) (s₁ s₂ : Fin M)
    (rest : Code Basis.standard 12) {d : Data 12} {P : Data 12 → Prop}
    (hrest : ∀ d₄ : Data 12, d₄.mem = d.mem → d₄.regs rX = d.mem s₁.val →
      d₄.regs rY = d.mem s₂.val → ∃ d', ExecWithin w rest d₄ d' k ∧ P d') :
    ∃ d', ExecWithin w
      (.seq (.op (.const rAddr s₁.val))
        (.seq (.op (.load rX rAddr))
          (.seq (.op (.const rAddr s₂.val))
            (.seq (.op (.load rY rAddr)) rest)))) d d' (4 + k) ∧ P d' := by
  obtain ⟨d', hex, hP⟩ := execWithin_loadReg_seq hM rX s₁
    (.seq (.op (.const rAddr s₂.val)) (.seq (.op (.load rY rAddr)) rest))
    (k := 2 + k) (d := d) (P := P) fun d₂ hmem₂ hrx₂ _ =>
      execWithin_loadReg_seq hM rY s₂ rest (k := k) (d := d₂) (P := P) fun d₄ hmem₄ hry₄ hoth₄ =>
        hrest d₄ (hmem₄.trans hmem₂)
          ((hoth₄ rX (by decide) (by decide)).trans hrx₂) (hmem₂ ▸ hry₄)
  exact ⟨d', hex.mono (by omega), hP⟩

private theorem execWithin_compileCREWOp {M w : ℕ} (hM : Fits w M) (op : CREWOp M)
    (d : Data 12) (hop : op.FitsOn w d.mem) :
    ∃ d' : Data 12,
      ExecWithin w (compileCREWOp op) d d' 8 ∧
      d'.mem = d.mem ∧ d'.regs rVal = op.eval d.mem := by
  cases op with
  | const v =>
    refine ⟨d.set rVal v, (ExecWithin.const hop).mono (by omega), rfl, ?_⟩
    simp [Data.set, CREWOp.eval]
  | copy src =>
    obtain ⟨d', hex, hmem, hval⟩ := execWithin_loadVal hM src d
    exact ⟨d', hex.mono (by omega), hmem, hval⟩
  | bin f s₁ s₂ =>
    obtain ⟨d', hex, hmem, hval⟩ := execWithin_loadPair_seq hM s₁ s₂ (.op (.bin f rVal rX rY))
      (k := 1) (d := d)
      (P := fun d' => d'.mem = d.mem ∧ d'.regs rVal = (CREWOp.bin f s₁ s₂).eval d.mem)
      fun d₄ hmem₄ hrx hry => by
        have hbin_fit : Fits w (f.eval (d₄.regs rX) (d₄.regs rY)) := by
          rw [hrx, hry]
          exact hop
        refine ⟨d₄.set rVal (f.eval (d₄.regs rX) (d₄.regs rY)), ExecWithin.bin hbin_fit,
          hmem₄, ?_⟩
        simp [Data.set, hrx, hry, CREWOp.eval]
    exact ⟨d', hex.mono (by omega), hmem, hval⟩
  | loadIndirect ptr =>
    obtain ⟨d', hex, hmem, hval⟩ := execWithin_loadReg_seq hM rX ptr
      (.seq (.op (.const rY M))
        (.branch (.lt rX rY) (.op (.load rVal rX)) (.op (.const rVal 0))))
      (k := 4) (d := d)
      (P := fun d' => d'.mem = d.mem ∧ d'.regs rVal = (CREWOp.loadIndirect ptr).eval d.mem)
      fun d₂ hmem₂ hrx₂ _ => by
        let d₃ := d₂.set rY M
        have hrx : d₃.regs rX = d.mem ptr.val := by
          have hne : rX ≠ rY := by decide
          simpa [d₃, Data.set, Function.update_of_ne hne] using hrx₂
        have hry : d₃.regs rY = M := by simp [d₃, Data.set]
        by_cases hlt : d.mem ptr.val < M
        · have hcond : (Cond.lt rX rY).Holds d₃ := by
            change d₃.regs rX < d₃.regs rY
            rw [hrx, hry]
            exact hlt
          refine ⟨d₃.set rVal (d₃.mem (d₃.regs rX)),
            (ExecWithin.seq (ExecWithin.const hM)
              (ExecWithin.branch_pos hcond ExecWithin.load)).mono (by omega), hmem₂, ?_⟩
          change d₃.mem (d₃.regs rX) = (CREWOp.loadIndirect ptr).eval d.mem
          rw [hrx]
          simp only [d₃, Data.set, hmem₂, CREWOp.eval, hlt, ↓reduceIte]
        · have hcond : ¬ (Cond.lt rX rY).Holds d₃ := by
            change ¬ (d₃.regs rX < d₃.regs rY)
            rw [hrx, hry]
            exact hlt
          refine ⟨d₃.set rVal 0,
            (ExecWithin.seq (ExecWithin.const hM)
              (ExecWithin.branch_neg hcond (ExecWithin.const (fits_zero w)))).mono (by omega),
            hmem₂, ?_⟩
          simp [d₃, Data.set, CREWOp.eval, hlt]
    exact ⟨d', hex.mono (by omega), hmem, hval⟩
  | condSelect cL cR isLt tS eS =>
    obtain ⟨d', hex, hmem, hval⟩ := execWithin_loadPair_seq hM cL cR
      (.branch (if isLt then .lt rX rY else .eq rX rY)
        (.seq (.op (.const rAddr tS.val)) (.op (.load rVal rAddr)))
        (.seq (.op (.const rAddr eS.val)) (.op (.load rVal rAddr))))
      (k := 4) (d := d)
      (P := fun d' => d'.mem = d.mem ∧
        d'.regs rVal = (CREWOp.condSelect cL cR isLt tS eS).eval d.mem)
      fun d₄ hmem₄ hrx hry => by
        have hholds : (if isLt then Cond.lt rX rY else Cond.eq rX rY).Holds d₄ ↔
            (if isLt then decide (d.mem cL.val < d.mem cR.val)
              else decide (d.mem cL.val = d.mem cR.val)) = true := by
          cases isLt <;> simp [Cond.Holds, hrx, hry]
        by_cases hcond : (if isLt then Cond.lt rX rY else Cond.eq rX rY).Holds d₄
        · have htrue := hholds.mp hcond
          obtain ⟨d₆, hex₆, hmem₆, hval₆⟩ := execWithin_loadVal hM tS d₄
          refine ⟨d₆, (ExecWithin.branch_pos hcond hex₆).mono (by omega), hmem₆.trans hmem₄, ?_⟩
          simp [hval₆, hmem₄, CREWOp.eval, htrue]
        · have hfalse : (if isLt then decide (d.mem cL.val < d.mem cR.val)
              else decide (d.mem cL.val = d.mem cR.val)) = false :=
            Bool.eq_false_iff.mpr (mt hholds.mpr hcond)
          obtain ⟨d₆, hex₆, hmem₆, hval₆⟩ := execWithin_loadVal hM eS d₄
          refine ⟨d₆, (ExecWithin.branch_neg hcond hex₆).mono (by omega), hmem₆.trans hmem₄, ?_⟩
          simp [hval₆, hmem₄, CREWOp.eval, hfalse]
    exact ⟨d', hex.mono (by omega), hmem, hval⟩

private def compilePass1 {P M : ℕ} (stage : CREWStage P M) :
    List (Fin P × ℕ) → Code Basis.standard 12
  | [] => .op (.copy 0 0)
  | (p, k) :: rest =>
    .seq
      (.seq (compileCREWOp (stage.op p))
        (.seq (.op (.const rAddr (M + k))) (.op (.store rAddr rVal))))
      (compilePass1 stage rest)

private theorem isRandFree_compilePass1 {P M : ℕ} (stage : CREWStage P M)
    (ps : List (Fin P × ℕ)) : (compilePass1 stage ps).IsRandFree := by
  induction ps with
  | nil => trivial
  | cons pk rest ih =>
    rcases pk with ⟨p, k⟩
    exact ⟨⟨isRandFree_compileCREWOp _, trivial, trivial⟩, ih⟩

private theorem execWithin_compilePass1 {P M w : ℕ} (stage : CREWStage P M)
    (hPM : P + M < 2 ^ w) (mem₀ : ℕ → ℕ)
    (hfits : ∀ p : Fin P, stage.active p = true → (stage.op p).FitsOn w mem₀)
    (ps : List (Fin P × ℕ))
    (hact : ∀ pk ∈ ps, stage.active pk.fst = true ∧ pk.snd < P)
    (hnd : (ps.map Prod.snd).Nodup)
    (d : Data 12) (hd : ∀ a, a < M → d.mem a = mem₀ a) :
    ∃ d₁ : Data 12,
      ExecWithin w (compilePass1 stage ps) d d₁ (10 * ps.length + 1) ∧
      (∀ a, a < M → d₁.mem a = mem₀ a) ∧
      (∀ pk ∈ ps, d₁.mem (M + pk.snd) = (stage.op pk.fst).eval mem₀) ∧
      (∀ j, (∀ pk ∈ ps, j ≠ M + pk.snd) → d₁.mem j = d.mem j) := by
  induction ps generalizing d with
  | nil =>
    refine ⟨d.set 0 (d.regs 0), ExecWithin.copy, hd, (fun _ h => by cases h), fun _ _ => rfl⟩
  | cons pk rest ih =>
    rcases pk with ⟨p, k⟩
    have hpk := hact (p, k) List.mem_cons_self
    have hM_fit : Fits w M := by wram_omega
    have hMk_fit : Fits w (M + k) := by wram_omega
    have hop_d : (stage.op p).FitsOn w d.mem := (CREWOp.fitsOn_congr hd).mpr (hfits p hpk.1)
    obtain ⟨d_op, hex_op, hmem_op, hval_op⟩ := execWithin_compileCREWOp hM_fit (stage.op p) d hop_d
    have hval_mem0 : d_op.regs rVal = (stage.op p).eval mem₀ :=
      hval_op.trans (CREWOp.eval_congr hd (stage.op p))
    let d_addr := d_op.set rAddr (M + k)
    let d_st := d_addr.write (d_addr.regs rAddr) (d_addr.regs rVal)
    have hst_addr : d_addr.regs rAddr = M + k := by simp [d_addr, Data.set]
    have hst_val : d_addr.regs rVal = (stage.op p).eval mem₀ := by
      have hne : rVal ≠ rAddr := by decide
      simp only [d_addr, Data.set, Function.update_of_ne hne]
      exact hval_mem0
    have hstep_exec : ExecWithin w
        (.seq (compileCREWOp (stage.op p))
          (.seq (.op (.const rAddr (M + k))) (.op (.store rAddr rVal)))) d d_st 10 :=
      (ExecWithin.seq hex_op (ExecWithin.seq (ExecWithin.const hMk_fit) ExecWithin.store)).mono
        (by omega)
    have hd_st_mem : ∀ x, d_st.mem x = Function.update d.mem (M + k) ((stage.op p).eval mem₀) x :=
      fun x => by
        change Function.update d_addr.mem (d_addr.regs rAddr) (d_addr.regs rVal) x = _
        rw [hst_addr, hst_val]
        have : d_addr.mem = d.mem := hmem_op
        rw [this]
    have hd_st_low : ∀ a, a < M → d_st.mem a = mem₀ a := fun a ha => by
      have hne : a ≠ M + k := by omega
      rw [hd_st_mem a, Function.update_of_ne hne, hd a ha]
    have hact_rest : ∀ q ∈ rest, stage.active q.fst = true ∧ q.snd < P := fun q hq =>
      hact q (List.mem_cons_of_mem _ hq)
    obtain ⟨hk_not_mem, hnd_rest⟩ := List.nodup_cons.mp hnd
    obtain ⟨d₁, hex_rest, hlow, hbuf, hpres⟩ := ih hact_rest hnd_rest d_st hd_st_low
    refine ⟨d₁, (ExecWithin.seq hstep_exec hex_rest).mono (by simp only [List.length_cons]; omega),
      hlow, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hqr
      · have hne_all : ∀ r ∈ rest, M + k ≠ M + r.snd := fun r hr heq =>
          hk_not_mem (List.mem_map.mpr ⟨r, hr, by omega⟩)
        rw [hpres (M + k) hne_all, hd_st_mem (M + k), Function.update_self]
      · exact hbuf q hqr
    · intro j hj
      have hj_ne : j ≠ M + k := hj (p, k) List.mem_cons_self
      have hj_rest : ∀ r ∈ rest, j ≠ M + r.snd := fun r hr => hj r (List.mem_cons_of_mem _ hr)
      rw [hpres j hj_rest, hd_st_mem j, Function.update_of_ne hj_ne]

private def compilePass2 {P M : ℕ} (stage : CREWStage P M) :
    List (Fin P × ℕ) → Code Basis.standard 12
  | [] => .op (.copy 0 0)
  | (p, k) :: rest =>
    .seq
      (.seq (.op (.const rAddr (M + k)))
        (.seq (.op (.load rVal rAddr))
          (.seq (.op (.const rAddr (stage.writeAddr p).val)) (.op (.store rAddr rVal)))))
      (compilePass2 stage rest)

private theorem isRandFree_compilePass2 {P M : ℕ} (stage : CREWStage P M)
    (ps : List (Fin P × ℕ)) : (compilePass2 stage ps).IsRandFree := by
  induction ps with
  | nil => trivial
  | cons pk rest ih => exact ⟨⟨trivial, trivial, trivial, trivial⟩, ih⟩

private theorem execWithin_compilePass2 {P M w : ℕ} (stage : CREWStage P M)
    (hPM : P + M < 2 ^ w) (mem₀ : ℕ → ℕ)
    (ps : List (Fin P × ℕ))
    (hk_lt : ∀ pk ∈ ps, pk.snd < P)
    (hnd_w : (ps.map fun pk => (stage.writeAddr pk.fst).val).Nodup)
    (d : Data 12)
    (hbuf : ∀ pk ∈ ps, d.mem (M + pk.snd) = (stage.op pk.fst).eval mem₀) :
    ∃ d₂ : Data 12,
      ExecWithin w (compilePass2 stage ps) d d₂ (4 * ps.length + 1) ∧
      (∀ pk ∈ ps, d₂.mem (stage.writeAddr pk.fst).val = (stage.op pk.fst).eval mem₀) ∧
      (∀ a, (∀ pk ∈ ps, a ≠ (stage.writeAddr pk.fst).val) → d₂.mem a = d.mem a) := by
  induction ps generalizing d with
  | nil =>
    refine ⟨d.set 0 (d.regs 0), ExecWithin.copy, (fun _ h => by cases h), fun _ _ => rfl⟩
  | cons pk rest ih =>
    rcases pk with ⟨p, k⟩
    have hMk_fit : Fits w (M + k) := by wram_omega [hk_lt (p, k) List.mem_cons_self]
    have hw_fit : Fits w (stage.writeAddr p).val := by wram_omega [(stage.writeAddr p).isLt]
    let d₁ := d.set rAddr (M + k)
    let d₂ := d₁.set rVal (d₁.mem (d₁.regs rAddr))
    let d₃ := d₂.set rAddr (stage.writeAddr p).val
    let d_st := d₃.write (d₃.regs rAddr) (d₃.regs rVal)
    have hst_addr : d₃.regs rAddr = (stage.writeAddr p).val := by simp [d₃, Data.set]
    have hst_val : d₃.regs rVal = (stage.op p).eval mem₀ := by
      have hv : d₁.mem (d₁.regs rAddr) = (stage.op p).eval mem₀ := by
        simpa [d₁, Data.set] using hbuf (p, k) List.mem_cons_self
      have hne : rVal ≠ rAddr := by decide
      simp only [d₃, d₂, Data.set, Function.update_of_ne hne, Function.update_self]
      exact hv
    have hstep : ExecWithin (B := Basis.standard) w
        (.seq (.op (.const rAddr (M + k)))
          (.seq (.op (.load rVal rAddr))
            (.seq (.op (.const rAddr (stage.writeAddr p).val)) (.op (.store rAddr rVal)))))
        d d_st 4 :=
      (ExecWithin.seq (ExecWithin.const hMk_fit)
        (ExecWithin.seq ExecWithin.load
          (ExecWithin.seq (ExecWithin.const hw_fit) ExecWithin.store))).mono (by omega)
    have hd_st_mem : ∀ x, d_st.mem x =
        Function.update d.mem (stage.writeAddr p).val ((stage.op p).eval mem₀) x := fun x => by
      change Function.update d₃.mem (d₃.regs rAddr) (d₃.regs rVal) x = _
      rw [hst_addr, hst_val]
      rfl
    have hbuf_rest : ∀ q ∈ rest, d_st.mem (M + q.snd) = (stage.op q.fst).eval mem₀ := fun q hq => by
      have hne : M + q.snd ≠ (stage.writeAddr p).val := by
        have := (stage.writeAddr p).isLt; omega
      rw [hd_st_mem (M + q.snd), Function.update_of_ne hne]
      exact hbuf q (List.mem_cons_of_mem _ hq)
    obtain ⟨hw_not_mem, hnd_rest⟩ := List.nodup_cons.mp hnd_w
    obtain ⟨df, hex_rest, hwr, hpres⟩ := ih (fun q hq => hk_lt q (List.mem_cons_of_mem _ hq))
      hnd_rest d_st hbuf_rest
    refine ⟨df, (ExecWithin.seq hstep hex_rest).mono (by simp only [List.length_cons]; omega),
      ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hqr
      · have hne_all : ∀ r ∈ rest, (stage.writeAddr p).val ≠ (stage.writeAddr r.fst).val :=
          fun r hr heq => hw_not_mem (List.mem_map.mpr ⟨r, hr, heq.symm⟩)
        rw [hpres _ hne_all, hd_st_mem _, Function.update_self]
      · exact hwr q hqr
    · intro a ha
      have ha_ne : a ≠ (stage.writeAddr p).val := ha (p, k) List.mem_cons_self
      have ha_rest : ∀ r ∈ rest, a ≠ (stage.writeAddr r.fst).val := fun r hr =>
        ha r (List.mem_cons_of_mem _ hr)
      rw [hpres a ha_rest, hd_st_mem a, Function.update_of_ne ha_ne]

private def compileStage {P M : ℕ} (stage : CREWStage P M) : Code Basis.standard 12 :=
  let ps := ((List.finRange P).filter fun p => stage.active p).zipIdx
  .seq (compilePass1 stage ps) (compilePass2 stage ps)

private theorem isRandFree_compileStage {P M : ℕ} (stage : CREWStage P M) :
    (compileStage stage).IsRandFree :=
  ⟨isRandFree_compilePass1 _ _, isRandFree_compilePass2 _ _⟩

private theorem execWithin_compileStage {P M w : ℕ} (stage : CREWStage P M)
    (hPM : P + M < 2 ^ w) (mem₀ : ℕ → ℕ)
    (hfits : ∀ p : Fin P, stage.active p = true → (stage.op p).FitsOn w mem₀)
    (d : Data 12) (hd : ∀ a, a < M → d.mem a = mem₀ a) :
    ∃ d' : Data 12,
      ExecWithin w (compileStage stage) d d' (14 * crewStageWork stage + 2) ∧
      ∀ a, a < M → d'.mem a = crewStageMem stage mem₀ a := by
  let acts := (List.finRange P).filter fun p => stage.active p
  let ps := acts.zipIdx
  have hlen_acts : acts.length ≤ P := by
    simpa only [List.length_finRange] using List.length_filter_le (fun p => stage.active p)
      (List.finRange P)
  have hlen_ps : ps.length = crewStageWork stage := List.length_zipIdx
  have hact_ps : ∀ pk ∈ ps, stage.active pk.fst = true ∧ pk.snd < P := by
    intro pk hpk
    have ⟨hmem, hlt⟩ : pk.fst ∈ acts ∧ pk.snd < acts.length := by
      have h := List.mem_iff_getElem?.mp hpk
      obtain ⟨idx, hidx⟩ := h
      have hi : idx < acts.length := by
        by_contra hge
        have hge_ps : idx ≥ ps.length := by
          rw [List.length_zipIdx]
          omega
        rw [List.getElem?_eq_none hge_ps] at hidx
        cases hidx
      rw [List.getElem?_eq_getElem (List.length_zipIdx.symm ▸ hi)] at hidx
      injection hidx with heq
      rw [List.getElem_zipIdx] at heq
      rcases pk with ⟨p, k⟩
      injection heq with hp hk
      subst hp hk
      exact ⟨List.getElem_mem hi, by omega⟩
    exact ⟨(List.mem_filter.mp hmem).2, lt_of_lt_of_le hlt hlen_acts⟩
  have hnd_snd : (ps.map Prod.snd).Nodup := by
    have hmap : ps.map Prod.snd = List.range acts.length := by
      refine List.ext_getElem (by simp [ps]) fun i hi _ => ?_
      simp [ps]
    rw [hmap]
    exact List.nodup_range
  have hmap_fst : ps.map Prod.fst = acts := by
    refine List.ext_getElem (by simp [ps]) fun i hi _ => ?_
    simp [ps]
  have hnd_w : (ps.map fun pk => (stage.writeAddr pk.fst).val).Nodup := by
    have hcomp : (ps.map fun pk => (stage.writeAddr pk.fst).val) =
        acts.map fun p => (stage.writeAddr p).val := by
      rw [← hmap_fst, List.map_map]
      rfl
    rw [hcomp]
    refine ((List.nodup_finRange P).filter _).map_on fun p₁ hp₁ p₂ hp₂ heq => ?_
    exact stage.disjoint_writes p₁ p₂ (List.mem_filter.mp hp₁).2
      (List.mem_filter.mp hp₂).2 (Fin.ext heq)
  obtain ⟨d₁, hex₁, hlow₁, hbuf₁, _⟩ :=
    execWithin_compilePass1 stage hPM mem₀ hfits ps hact_ps hnd_snd d hd
  obtain ⟨d₂, hex₂, hwr₂, hpres₂⟩ :=
    execWithin_compilePass2 stage hPM mem₀ ps (fun pk hpk => (hact_ps pk hpk).2) hnd_w d₁ hbuf₁
  have hsteps : 10 * ps.length + 1 + (4 * ps.length + 1) ≤ 14 * crewStageWork stage + 2 := by
    rw [hlen_ps]
    omega
  refine ⟨d₂, (ExecWithin.seq hex₁ hex₂).mono hsteps, fun a ha => ?_⟩
  by_cases hex : ∃ p : Fin P, stage.active p = true ∧ (stage.writeAddr p).val = a
  · obtain ⟨p, hp, hwa⟩ := hex
    have hp_acts : p ∈ acts := List.mem_filter.mpr ⟨List.mem_finRange p, hp⟩
    have hp_map : p ∈ ps.map Prod.fst := by rwa [hmap_fst]
    obtain ⟨pk, hpk, hpfst⟩ := List.mem_map.mp hp_map
    have hwr := hwr₂ pk hpk
    rw [hpfst, hwa] at hwr
    rw [hwr, ← hwa, crewStageMem_write stage mem₀ hp]
  · push Not at hex
    have hna : ∀ pk ∈ ps, a ≠ (stage.writeAddr pk.fst).val := fun pk hpk heq =>
      hex pk.fst (hact_ps pk hpk).1 heq.symm
    rw [hpres₂ a hna, hlow₁ a ha, crewStageMem_unwritten stage mem₀ hex]

private def compileStageList {P M T : ℕ} (sched : Fin T → CREWStage P M) :
    List (Fin T) → Code Basis.standard 12
  | [] => .op (.copy 0 0)
  | t :: ts => .seq (compileStage (sched t)) (compileStageList sched ts)

private theorem isRandFree_compileStageList {P M T : ℕ} (sched : Fin T → CREWStage P M)
    (ts : List (Fin T)) : (compileStageList sched ts).IsRandFree := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨isRandFree_compileStage _, ih⟩

private theorem execWithin_compileStageList {P M T w : ℕ} (sched : Fin T → CREWStage P M)
    (hPM : P + M < 2 ^ w) (ts : List (Fin T)) (mem₀ : ℕ → ℕ)
    (hmem₀ : ∀ a, a < M → Fits w (mem₀ a))
    (hfits : ∀ (i : ℕ) (hi : i < ts.length) (p : Fin P),
      (sched ts[i]).active p = true →
      ((sched ts[i]).op p).FitsOn w
        ((ts.take i).foldl (fun acc t => crewStageMem (sched t) acc) mem₀))
    (d : Data 12) (hd : ∀ a, a < M → d.mem a = mem₀ a) :
    ∃ d' : Data 12,
      ExecWithin w (compileStageList sched ts) d d'
        (14 * (ts.map fun t => crewStageWork (sched t)).sum + 2 * ts.length + 1) ∧
      (∀ a, a < M → Fits w (d'.mem a)) ∧
      ∀ a, a < M →
        d'.mem a = (ts.foldl (fun acc t => crewStageMem (sched t) acc) mem₀) a := by
  induction ts generalizing mem₀ d with
  | nil =>
    refine ⟨d.set 0 (d.regs 0), ExecWithin.copy, fun a ha => hd a ha ▸ hmem₀ a ha, hd⟩
  | cons t ts ih =>
    have hfits₀ : ∀ p : Fin P, (sched t).active p = true → ((sched t).op p).FitsOn w mem₀ :=
      fun p hp => hfits 0 (Nat.zero_lt_succ ts.length) p hp
    obtain ⟨d₁, hex₁, hmem₁⟩ := execWithin_compileStage (sched t) hPM mem₀ hfits₀ d hd
    have hfits₁ : ∀ a, a < M → Fits w (crewStageMem (sched t) mem₀ a) :=
      crewStageMem_fits (sched t) hmem₀ hfits₀
    have hfits_tail : ∀ (i : ℕ) (hi : i < ts.length) (p : Fin P),
        (sched ts[i]).active p = true →
        ((sched ts[i]).op p).FitsOn w
          ((ts.take i).foldl (fun acc s => crewStageMem (sched s) acc)
            (crewStageMem (sched t) mem₀)) :=
      fun i hi p hp => hfits (i + 1) (Nat.succ_lt_succ hi) p hp
    obtain ⟨d₂, hex₂, hfits₂, hmem₂⟩ := ih (crewStageMem (sched t) mem₀) hfits₁ hfits_tail d₁ hmem₁
    refine ⟨d₂, (ExecWithin.seq hex₁ hex₂).mono ?_, hfits₂, hmem₂⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Per-schedule two-pass write-buffered unrolling of a static-write synchronous `CREW` schedule
into loop-free deterministic `rand`-free code. Inactive processors are filtered statically.
Indirect loads and conditional selects emit data-dependent branches. Pass 1 buffers outputs
in `[M, M + P)` while preserving `[0, M)`. -/
def compileCREWToWordRAM {P M T : ℕ}
    (sched : Fin T → CREWStage P M) : Code Basis.standard 12 :=
  compileStageList sched (List.finRange T)

private theorem size_compileStage {P M : ℕ} (stage : CREWStage P M) :
    7 * crewStageWork stage + 2 ≤ (compileStage stage).size ∧
      (compileStage stage).size ≤ 16 * crewStageWork stage + 2 := by
  have hpasses (ps : List (Fin P × ℕ)) :
      7 * ps.length + 2 ≤ (compilePass1 stage ps).size + (compilePass2 stage ps).size ∧
        (compilePass1 stage ps).size + (compilePass2 stage ps).size ≤ 16 * ps.length + 2 := by
    induction ps with
    | nil => simp [compilePass1, compilePass2]
    | cons pk ps ih =>
      obtain ⟨p, k⟩ := pk
      simp only [compilePass1, compilePass2, Code.size_seq, Code.size_op, List.length_cons]
      have hop : 1 ≤ (compileCREWOp (stage.op p)).size ∧
          (compileCREWOp (stage.op p)).size ≤ 10 := by
        cases stage.op p <;>
          simp only [compileCREWOp, Code.size_seq, Code.size_op, Code.size_branch] <;> decide
      omega
  simpa only [compileStage, Code.size_seq, List.length_zipIdx, crewStageWork] using
    hpasses ((List.finRange P).filter fun p => stage.active p).zipIdx

/-- Assembled size counts both arms of each branch. Each active task costs 7 to 16
instructions, each stage has two pass terminators, and the schedule has a final no-op. -/
theorem size_compileCREWToWordRAM {P M T : ℕ} (sched : Fin T → CREWStage P M) :
    7 * crewActiveWork sched + 2 * T + 1 ≤ (compileCREWToWordRAM sched).size ∧
      (compileCREWToWordRAM sched).size ≤ 16 * crewActiveWork sched + 2 * T + 1 := by
  have h (ts : List (Fin T)) :
      7 * (ts.map fun t => crewStageWork (sched t)).sum + 2 * ts.length + 1 ≤
        (compileStageList sched ts).size ∧
      (compileStageList sched ts).size ≤
        16 * (ts.map fun t => crewStageWork (sched t)).sum + 2 * ts.length + 1 := by
    induction ts with
    | nil => simp [compileStageList]
    | cons t ts ih =>
      simp only [compileStageList, Code.size_seq, List.map_cons, List.sum_cons, List.length_cons]
      have := size_compileStage (sched t)
      omega
  simpa only [compileCREWToWordRAM, crewActiveWork, List.length_finRange] using h (List.finRange T)

/-- **Per-schedule work-time `WordRAM` lowering of static-write synchronous `CREW` schedules**
(original two-pass unroller implementing the work-time principle of [Brent1974], Lemma 2): for any
`T`-stage static-write `CREW` schedule of active work `W` (`active`, `writeAddr`, and `op` are
data-independent; no indirect or runtime-conditional writes), `compileCREWToWordRAM sched` unrolls
all `T` stages and `W` active operations into loop-free `rand`-free code with conditional
branches. See `size_compileCREWToWordRAM` for the separate code-size bound. On every initial
memory `initMem` satisfying `MemRepresents M w initMem`
and reachable-state non-overflow `CREWScheduleFits sched w initMem.mem`, it executes within
`14 * W + 2 * T + 1` instructions (`ExecWithin`), using `[M, M + P)` as a Pass 1 scratch buffer
while preserving `[0, M)` and computing the exact final memory state `crewRunMem`. -/
theorem execWithin_compileCREWToWordRAM {P M T w : ℕ}
    (sched : Fin T → CREWStage P M) (hfit : P + M < 2 ^ w) :
    (compileCREWToWordRAM sched).IsRandFree ∧
      ∀ initMem : Data 12, MemRepresents M w initMem →
        CREWScheduleFits sched w initMem.mem →
        ∃ finalMem : Data 12,
          ExecWithin w (compileCREWToWordRAM sched) initMem finalMem
            (14 * crewActiveWork sched + 2 * T + 1) ∧
          MemRepresents M w finalMem ∧
          ∀ a : Fin M, finalMem.mem a.val = crewRunMem sched initMem.mem a.val := by
  refine ⟨isRandFree_compileStageList sched _, fun initMem hinit hsched => ?_⟩
  have hfits_list : ∀ (i : ℕ) (hi : i < (List.finRange T).length) (p : Fin P),
      (sched (List.finRange T)[i]).active p = true →
      ((sched (List.finRange T)[i]).op p).FitsOn w
        (((List.finRange T).take i).foldl (fun acc t => crewStageMem (sched t) acc)
          initMem.mem) := by
    intro i hi p hp
    have hiT : i < T := by simpa only [List.length_finRange] using hi
    have hget : (List.finRange T)[i] = ⟨i, hiT⟩ := List.getElem_finRange hi
    rw [hget] at hp ⊢
    exact hsched ⟨i, hiT⟩ p hp
  obtain ⟨df, hex, hfits, hmem⟩ := execWithin_compileStageList sched hfit
    (List.finRange T) initMem.mem hinit hfits_list initMem (fun _ _ => rfl)
  refine ⟨df, ?_, hfits, fun a => hmem a.val a.isLt⟩
  simpa only [compileCREWToWordRAM, crewActiveWork, List.length_finRange] using hex

/-- Single-round synchronous `CREW` pointer-jumping stage (`parent[v] := parent[parent[v]]`) over
`n` vertices in shared memory `[0, n)` [ChongHanLam2001]. -/
@[expose] def boruvkaPointerJumpStage (n : ℕ) : CREWStage n n where
  active _ := true
  writeAddr v := v
  op v := .loadIndirect v
  disjoint_writes _ _ _ _ h := h

/-- `R`-round parallel pointer-jumping `CREW` schedule over `n` vertices. -/
@[expose] def pointerJumpSchedule (n R : ℕ) : Fin R → CREWStage n n :=
  fun _ => boruvkaPointerJumpStage n

private theorem crewStageMem_pointerJump {n : ℕ} {mem : ℕ → ℕ}
    (hdom : ∀ v < n, mem v < n) {v : ℕ} (hv : v < n) :
    crewStageMem (boruvkaPointerJumpStage n) mem v = mem (mem v) := by
  have h := crewStageMem_write (boruvkaPointerJumpStage n) mem (p := ⟨v, hv⟩) rfl
  simpa only [boruvkaPointerJumpStage, CREWOp.eval, hdom v hv, ↓reduceIte] using h

/-- **`2^R`-doubling law for parallel pointer-jumping**: running `pointerJumpSchedule n R` on a
parent array `mem` over `[0, n)` has exact active work `n * R` and computes `mem^[2 ^ R] v` for
every vertex `v : Fin n`. -/
theorem crewRunMem_pointerJump_eq_iterate {n R : ℕ}
    (mem : ℕ → ℕ) (hdom : ∀ v < n, mem v < n) :
    crewActiveWork (pointerJumpSchedule n R) = n * R ∧
      ∀ v : Fin n, crewRunMem (pointerJumpSchedule n R) mem v.val = mem^[2 ^ R] v.val := by
  have hwork : crewActiveWork (pointerJumpSchedule n R) = n * R := by
    simp [crewActiveWork, crewStageWork, pointerJumpSchedule, boruvkaPointerJumpStage,
      Nat.mul_comm]
  refine ⟨hwork, fun v => ?_⟩
  have hfold : ∀ (ts : List (Fin R)) (m : ℕ → ℕ), (∀ x < n, m x < n) →
      (∀ x < n, (ts.foldl (fun acc _ => crewStageMem (boruvkaPointerJumpStage n) acc) m) x =
        m^[2 ^ ts.length] x) := by
    intro ts
    induction ts with
    | nil => intro m _ x _; simp
    | cons _ ts ih =>
      intro m hm x hx
      rw [List.foldl_cons, List.length_cons]
      have hm1 : ∀ y < n, crewStageMem (boruvkaPointerJumpStage n) m y < n := fun y hy => by
        rw [crewStageMem_pointerJump hm hy]
        exact hm (m y) (hm y hy)
      have hstep : ∀ y < n, crewStageMem (boruvkaPointerJumpStage n) m y = m^[2] y :=
        fun y hy => crewStageMem_pointerJump hm hy
      rw [ih _ hm1 x hx]
      have hiter : ∀ k y, y < n →
          (crewStageMem (boruvkaPointerJumpStage n) m)^[k] y = m^[2 * k] y := by
        intro k
        induction k with
        | zero => intro y _; simp
        | succ k ihk =>
          intro y hy
          rw [Function.iterate_succ_apply, hstep y hy, ihk (m^[2] y) (hm (m y) (hm y hy)),
            ← Function.iterate_add_apply]
          rfl
      rw [hiter (2 ^ ts.length) x hx, pow_succ']
  have := hfold (List.finRange R) mem hdom v.val v.isLt
  simpa only [crewRunMem, pointerJumpSchedule, List.length_finRange] using this

/-- **Intermediate `O(log n)`-round rooted-forest flattening step by parallel pointer-jumping**
(a standard PRAM forest-contraction subroutine, after [ChongHanLam2001]; does not prove
Chong–Han–Lam's `O(log n)`-time `EREW` PRAM optimal MST algorithm, which remains open): if every
vertex in `[0, n)` reaches a root (`mem r = r`) within `n` parent steps, then `Nat.size n` rounds
of `CREW` pointer-jumping map every vertex to its root with work `n * Nat.size n`. -/
theorem pointerJump_converges_in_log_rounds {n : ℕ}
    (mem : ℕ → ℕ) (hdom : ∀ v < n, mem v < n)
    (hroot : ∀ v < n, ∃ k ≤ n, mem (mem^[k] v) = mem^[k] v) :
    crewActiveWork (pointerJumpSchedule n (Nat.size n)) = n * Nat.size n ∧
      ∀ v : Fin n,
        let r := crewRunMem (pointerJumpSchedule n (Nat.size n)) mem v.val
        r < n ∧ mem r = r ∧ ∃ k ≤ n, mem^[k] v.val = r := by
  obtain ⟨hwork, hrun⟩ := crewRunMem_pointerJump_eq_iterate (R := Nat.size n) mem hdom
  refine ⟨hwork, fun v => ?_⟩
  dsimp only
  rw [hrun v]
  obtain ⟨k, hkn, hfix⟩ := hroot v.val v.isLt
  have hge : k ≤ 2 ^ Nat.size n := hkn.trans (Nat.lt_size_self n).le
  have hiter_fix : ∀ d, mem^[k + d] v.val = mem^[k] v.val := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show k + (d + 1) = (k + d) + 1 by omega, Function.iterate_succ_apply', ih, hfix]
  have heq : mem^[2 ^ Nat.size n] v.val = mem^[k] v.val := by
    rw [show 2 ^ Nat.size n = k + (2 ^ Nat.size n - k) by omega]
    exact hiter_fix _
  have hlt_iter : ∀ j, mem^[j] v.val < n := by
    intro j
    induction j with
    | zero => exact v.isLt
    | succ j ih => rw [Function.iterate_succ_apply']; exact hdom _ ih
  rw [heq]
  exact ⟨hlt_iter k, hfix, k, hkn, rfl⟩

/-! ### Part 4: Static-Addressing 1-Bit Boolean `CREW`-to-`LogspaceUniformNC (k + 1)` Compilation -/

/-- Schedule index `(inputLen, stage, proc)` addressing processor `proc` at synchronous stage
`stage` on input length `inputLen` of a `UniformBoolCREWFamily`. -/
structure CREWIndex where
  /-- Input bitstring length `n`. -/
  inputLen : ℕ
  /-- Zero-based synchronous stage index `t`. -/
  stage : ℕ
  /-- Zero-based processor index `p`. -/
  proc : ℕ
deriving DecidableEq

/-- Binary encoding of `CREWIndex` as framed `inputLen`, framed `stage`, and `proc`. -/
enc_structure encCREWIndex : CREWIndex where
  inputLen : encNat,
  stage : encNat,
  proc : encNat

/-- `L`-uniform polynomial-processor static-addressing 1-bit Boolean `CREW` schedule family with
`O((log₂ n)^k)` stages and runtime conditional writes. Memory cells hold 1 bit and all four
addresses `(condCell, writeCell, arg1, arg2)` are statically fixed functions of `(n, t, p)` (no
indirect read/write, multi-bit word arithmetic, or local processor state). Each processor
`p < numProcs n` in stage `t < numStages n` evaluates a De Morgan gate `valOp` on memory cells
`(arg1, arg2)`, fires iff `active` holds and `mem[condCell] = true`, and writes to `writeCell`
under pairwise `DisjointWrites`. -/
structure UniformBoolCREWFamily (k : ℕ) where
  /-- Number of shared 1-bit memory cells for input length `n` (at least `max n 1`). -/
  memCells : ℕ → ℕ
  /-- Initial value of each non-input cell. With `true`, an unwritten scratch cell
  supplies a permanent guard for unconditional writes, even on the all-zero input. -/
  scratchInit : Bool := false
  /-- Number of processors for input length `n` (at least `1`). -/
  numProcs : ℕ → ℕ
  /-- Number of synchronous stages for input length `n`. -/
  numStages : ℕ → ℕ
  /-- Output memory cell read after `numStages n` stages. -/
  outCell : ℕ → ℕ
  /-- Static processor activation flag at `(n, t, p)`. -/
  active : ℕ → ℕ → ℕ → Bool
  /-- Runtime guard memory cell checked by processor `p` in stage `t`. -/
  condCell : ℕ → ℕ → ℕ → ℕ
  /-- Target memory cell written by processor `p` in stage `t`. -/
  writeCell : ℕ → ℕ → ℕ → ℕ
  /-- Boolean gate evaluated by processor `p` in stage `t`. -/
  valOp : ℕ → ℕ → ℕ → Op
  /-- First input memory cell for `valOp`. -/
  arg1 : ℕ → ℕ → ℕ → ℕ
  /-- Second input memory cell for `valOp`. -/
  arg2 : ℕ → ℕ → ℕ → ℕ
  /-- Initial input fits in shared memory and memory is nonempty. -/
  memCells_ge : ∀ n, max n 1 ≤ memCells n
  /-- At least one processor exists. -/
  numProcs_pos : ∀ n, 1 ≤ numProcs n
  /-- Output cell lies within shared memory. -/
  outCell_lt : ∀ n, outCell n < memCells n
  /-- Guard, target, and operand cells lie within shared memory. -/
  cells_lt : ∀ n t p, t < numStages n → p < numProcs n →
    condCell n t p < memCells n ∧ writeCell n t p < memCells n ∧
      arg1 n t p < memCells n ∧ arg2 n t p < memCells n
  /-- Stage depth bound `numStages n ≤ c_T * (Nat.log 2 n + 1) ^ k`. -/
  stageConst : ℕ
  numStages_le : ∀ n, numStages n ≤ stageConst * (Nat.log 2 n + 1) ^ k
  /-- Polynomial shared-memory and processor bounds. -/
  poly_memCells : PolynomiallyBounded memCells
  poly_numProcs : PolynomiallyBounded numProcs
  /-- Linear-workspace (`L`-uniform) description of all geometry and per-processor schedules. -/
  inSpace_memCells : ComputableInSpaceWithOutput memCells encNat encNat (fun n => (encNat n).length)
  inSpace_numProcs : ComputableInSpaceWithOutput numProcs encNat encNat (fun n => (encNat n).length)
  inSpace_numStages :
    ComputableInSpaceWithOutput numStages encNat encNat (fun n => (encNat n).length)
  inSpace_outCell : ComputableInSpaceWithOutput outCell encNat encNat (fun n => (encNat n).length)
  inSpace_active : ComputableInSpaceWithOutput
    (fun s : CREWIndex => active s.inputLen s.stage s.proc)
    encCREWIndex encBool (fun s => (encCREWIndex s).length)
  inSpace_condCell : ComputableInSpaceWithOutput
    (fun s : CREWIndex => condCell s.inputLen s.stage s.proc)
    encCREWIndex encNat (fun s => (encCREWIndex s).length)
  inSpace_writeCell : ComputableInSpaceWithOutput
    (fun s : CREWIndex => writeCell s.inputLen s.stage s.proc)
    encCREWIndex encNat (fun s => (encCREWIndex s).length)
  inSpace_valOp : ComputableInSpaceWithOutput
    (fun s : CREWIndex => valOp s.inputLen s.stage s.proc)
    encCREWIndex encOp (fun s => (encCREWIndex s).length)
  inSpace_arg1 : ComputableInSpaceWithOutput
    (fun s : CREWIndex => arg1 s.inputLen s.stage s.proc)
    encCREWIndex encNat (fun s => (encCREWIndex s).length)
  inSpace_arg2 : ComputableInSpaceWithOutput
    (fun s : CREWIndex => arg2 s.inputLen s.stage s.proc)
    encCREWIndex encNat (fun s => (encCREWIndex s).length)

/-- Evaluate a single De Morgan operation on two Boolean operand values. -/
@[expose] def evalBoolOp (op : Op) (b₁ b₂ : Bool) : Bool :=
  match op with
  | .const c => c
  | .not => !b₁
  | .and => b₁ && b₂
  | .or => b₁ || b₂

/-- Synchronous Boolean `CREW` memory state after `t` stages on input `x : BitString n`. -/
@[expose] def UniformBoolCREWFamily.evalMem {k : ℕ} (F : UniformBoolCREWFamily k)
    {n : ℕ} (x : BitString n) : ℕ → ℕ → Bool
  | 0, a => if h : a < n then x ⟨a, h⟩ else F.scratchInit
  | t + 1, a =>
    let prev := F.evalMem x t
    let writer? := (List.range (F.numProcs n)).find? fun p =>
      F.active n t p && prev (F.condCell n t p) && decide (F.writeCell n t p = a)
    match writer? with
    | some p => evalBoolOp (F.valOp n t p) (prev (F.arg1 n t p)) (prev (F.arg2 n t p))
    | none => prev a

/-- Pairwise write-conflict-free (`CREW`) predicate on all reachable runs of `F`: in every stage
`t < F.numStages n`, at most one firing processor targets any memory cell `a`. -/
@[expose] def UniformBoolCREWFamily.DisjointWrites {k : ℕ} (F : UniformBoolCREWFamily k) : Prop :=
  ∀ (n : ℕ) (x : BitString n) (t : ℕ), t < F.numStages n →
    ∀ p₁ p₂, p₁ < F.numProcs n → p₂ < F.numProcs n →
      F.active n t p₁ = true → F.evalMem x t (F.condCell n t p₁) = true →
      F.active n t p₂ = true → F.evalMem x t (F.condCell n t p₂) = true →
      F.writeCell n t p₁ = F.writeCell n t p₂ → p₁ = p₂

/-- Language decided by `F : UniformBoolCREWFamily k`. -/
@[expose] def UniformBoolCREWFamily.language {k : ℕ}
    (F : UniformBoolCREWFamily k) : Language Bool :=
  {w | F.evalMem (fun i : Fin w.length => w[i.val])
      (F.numStages w.length) (F.outCell w.length) = true}

section StockmeyerVishkin

open Cslib.Circuits.Circuit _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput

private def svCell (M : ℕ) (hM : 0 < M) (c : ℕ) : Fin M :=
  if h : c < M then ⟨c, h⟩ else ⟨0, hM⟩

private theorem svCell_eq {M : ℕ} (hM : 0 < M) {c : ℕ} (hc : c < M) :
    svCell M hM c = ⟨c, hc⟩ := by
  simp [svCell, hc]

private theorem memCells_pos {k : ℕ} (F : UniformBoolCREWFamily k) (n : ℕ) :
    0 < F.memCells n :=
  lt_of_lt_of_le Nat.zero_lt_one ((le_max_right n 1).trans (F.memCells_ge n))

private def svOpFormula {M : ℕ} (op : Op) (w₁ w₂ : Fin M) : Formula signature M :=
  match op with
  | .const b => Formula.const b
  | .not => Formula.not (.input w₁)
  | .and => Formula.and (.input w₁) (.input w₂)
  | .or => Formula.or (.input w₁) (.input w₂)

private theorem eval_svOpFormula {M : ℕ} (op : Op) (w₁ w₂ : Fin M) (x : BitString M) :
    (svOpFormula op w₁ w₂).eval interpretation x = evalBoolOp op (x w₁) (x w₂) := by
  cases op <;> rfl

private theorem size_svOpFormula {M : ℕ} (op : Op) (w₁ w₂ : Fin M) :
    (svOpFormula op w₁ w₂).size = 1 := by
  cases op <;> simp [svOpFormula]

@[local circuit_bound]
private theorem depth_svOpFormula_le {M : ℕ} (op : Op) (w₁ w₂ : Fin M) :
    (svOpFormula op w₁ w₂).depth ≤ 1 := by
  cases op <;> simp [svOpFormula]

private def svOrPair : Circuit signature (2 + 2) 2 :=
  (Formula.or (.input 0) (.input 2)).toCircuit.append
    (Formula.or (.input 1) (.input 3)).toCircuit

private theorem eval_svOrPair (u v : BitString 2) (j : Fin 2) :
    svOrPair.eval interpretation (Fin.append u v) j = (u j || v j) := by
  fin_cases j <;> simp [svOrPair, Fin.append, Fin.addCases]

@[local circuit_bound]
private theorem depth_svOrPair_le : svOrPair.depth ≤ 1 := by
  circuit_bound [svOrPair]

private theorem gateOutputs_svOrPair : svOrPair.GateOutputs :=
  GateOutputs.append (GateOutputs.formula_gate (σ := signature) Op.or _)
    (GateOutputs.formula_gate (σ := signature) Op.or _)

private def svFalsePair (M : ℕ) : Circuit signature M 2 :=
  (Formula.const false).toCircuit.append (Formula.const false).toCircuit

private theorem eval_svFalsePair (M : ℕ) (x : BitString M) (j : Fin 2) :
    (svFalsePair M).eval interpretation x j = false := by
  fin_cases j <;> simp [svFalsePair, Fin.append, Fin.addCases]

@[local circuit_bound]
private theorem depth_svFalsePair_le (M : ℕ) : (svFalsePair M).depth ≤ 1 := by
  circuit_bound [svFalsePair]

private theorem eval_balanced_svOrPair_eq_true {M P : ℕ}
    (cs : Fin P → Circuit signature M 2) (x : BitString M) (j : Fin 2) :
    (Circuit.balanced svOrPair (svFalsePair M) (List.ofFn cs)).eval interpretation x j = true ↔
      ∃ p : Fin P, (cs p).eval interpretation x j = true := by
  rw [Circuit.eval_balanced]
  have h := List.balancedFold_induction
    (op := fun u v => svOrPair.eval interpretation (Fin.append u v))
    (e := (svFalsePair M).eval interpretation x)
    (f := fun c : Circuit signature M 2 => c.eval interpretation x)
    (p := fun l v => v j = true ↔ ∃ c ∈ l, c.eval interpretation x j = true)
    (by simp [eval_svFalsePair])
    (fun c => by simp)
    (fun _ _ u v _ _ hu hv => by
      simp only [eval_svOrPair, Bool.or_eq_true, hu, hv, List.mem_append, or_and_right, exists_or])
    (List.ofFn cs)
  simpa [List.mem_ofFn] using h

private def svProcLeaf {k : ℕ} (F : UniformBoolCREWFamily k) (n t a p : ℕ) :
    Circuit signature (F.memCells n) 2 :=
  let hM := memCells_pos F n
  if F.active n t p && decide (F.writeCell n t p = a) then
    let c := svCell (F.memCells n) hM (F.condCell n t p)
    (Formula.input c).toCircuit.append
      (Formula.and (.input c)
        (svOpFormula (F.valOp n t p)
          (svCell (F.memCells n) hM (F.arg1 n t p))
          (svCell (F.memCells n) hM (F.arg2 n t p)))).toCircuit
  else
    svFalsePair (F.memCells n)

private theorem size_svProcLeaf {k : ℕ} (F : UniformBoolCREWFamily k) (n t a p : ℕ) :
    (svProcLeaf F n t a p).size = 2 := by
  dsimp only [svProcLeaf, svFalsePair]
  split_ifs <;> simp [size_svOpFormula]

@[local circuit_bound]
private theorem depth_svProcLeaf_le {k : ℕ} (F : UniformBoolCREWFamily k) (n t a p : ℕ) :
    (svProcLeaf F n t a p).depth ≤ 2 := by
  circuit_bound [svProcLeaf]

private theorem eval_svProcLeaf_eq_true {k n t a : ℕ} (F : UniformBoolCREWFamily k)
    (x : BitString n) (ht : t < F.numStages n) (p : Fin (F.numProcs n)) :
    let mem : BitString (F.memCells n) := fun i => F.evalMem x t i.val
    ((svProcLeaf F n t a p.val).eval interpretation mem 0 = true ↔
      F.active n t p.val = true ∧ F.evalMem x t (F.condCell n t p.val) = true ∧
        F.writeCell n t p.val = a) ∧
    ((svProcLeaf F n t a p.val).eval interpretation mem 1 = true ↔
      F.active n t p.val = true ∧ F.evalMem x t (F.condCell n t p.val) = true ∧
        F.writeCell n t p.val = a ∧
        evalBoolOp (F.valOp n t p.val)
          (F.evalMem x t (F.arg1 n t p.val)) (F.evalMem x t (F.arg2 n t p.val)) = true) := by
  intro mem
  have hc := F.cells_lt n t p.val ht p.isLt
  have hM := memCells_pos F n
  dsimp only [svProcLeaf]
  by_cases hact : F.active n t p.val && decide (F.writeCell n t p.val = a)
  · simp only [hact, ↓reduceIte, Circuit.eval_append]
    have hact' : F.active n t p.val = true ∧ F.writeCell n t p.val = a := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hact
    refine ⟨?_, ?_⟩
    · change (Formula.input _).toCircuit.eval interpretation mem 0 = true ↔ _
      simp [svCell_eq hM hc.1, mem, hact'.1, hact'.2]
    · change (Formula.and _ _).toCircuit.eval interpretation mem 0 = true ↔ _
      simp [svCell_eq hM hc.1, svCell_eq hM hc.2.2.1, svCell_eq hM hc.2.2.2,
        eval_svOpFormula, mem, hact'.1, hact'.2]
  · simp only [hact, Bool.false_eq_true, ↓reduceIte, eval_svFalsePair, Bool.false_eq_true,
      false_iff]
    have hno : ¬ (F.active n t p.val = true ∧ F.writeCell n t p.val = a) := fun h =>
      hact (by simp [h.1, h.2])
    exact ⟨fun ⟨h1, _, h2⟩ => hno ⟨h1, h2⟩, fun ⟨h1, _, h2, _⟩ => hno ⟨h1, h2⟩⟩

private def svMuxFormula : Formula signature (2 + 1) :=
  Formula.or (.input 1) (Formula.and (Formula.not (.input 0)) (.input 2))

private def svCellCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n t : ℕ)
    (a : Fin (F.memCells n)) : Circuit signature (F.memCells n) 1 :=
  svMuxFormula.toCircuit.comp
    ((Circuit.balanced svOrPair (svFalsePair (F.memCells n))
        (List.ofFn fun p : Fin (F.numProcs n) => svProcLeaf F n t a.val p.val)).append
      (Formula.input a).toCircuit)

private theorem size_svCellCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n t : ℕ)
    (a : Fin (F.memCells n)) :
    (svCellCircuit F n t a).size = 2 * F.numProcs n + 2 * (F.numProcs n - 1) + 3 := by
  have hne : (List.ofFn fun p : Fin (F.numProcs n) => svProcLeaf F n t a.val p.val) ≠ [] := by
    simp [Nat.ne_of_gt (F.numProcs_pos n)]
  simp only [svCellCircuit, svMuxFormula, svOrPair, Circuit.size_comp, Circuit.size_append,
    Circuit.size_balanced _ _ hne, List.map_ofFn, List.sum_ofFn, List.length_ofFn,
    size_svProcLeaf, Function.comp_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Formula.size_toCircuit, Formula.size_or, Formula.size_and, Formula.size_not,
    Formula.size_input]
  ring

@[local circuit_bound]
private theorem depth_svCellCircuit_le {k : ℕ} (F : UniformBoolCREWFamily k) (n t : ℕ)
    (a : Fin (F.memCells n)) :
    (svCellCircuit F n t a).depth ≤ Nat.clog 2 (F.numProcs n) + 5 := by
  circuit_bound [svCellCircuit, svMuxFormula]

private theorem gateOutputs_svCellCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n t : ℕ)
    (a : Fin (F.memCells n)) : (svCellCircuit F n t a).GateOutputs :=
  GateOutputs.comp (GateOutputs.formula_gate (σ := signature) Op.or _)

private theorem eval_svCellCircuit {k n t : ℕ} (F : UniformBoolCREWFamily k)
    (hdisj : F.DisjointWrites) (x : BitString n) (ht : t < F.numStages n)
    (a : Fin (F.memCells n)) :
    (svCellCircuit F n t a).eval interpretation (fun i => F.evalMem x t i.val) 0 =
      F.evalMem x (t + 1) a.val := by
  let mem : BitString (F.memCells n) := fun i => F.evalMem x t i.val
  let tree := Circuit.balanced svOrPair (svFalsePair (F.memCells n))
    (List.ofFn fun p : Fin (F.numProcs n) => svProcLeaf F n t a.val p.val)
  have hany : tree.eval interpretation mem 0 = true ↔
      ∃ p : Fin (F.numProcs n), F.active n t p.val = true ∧
        F.evalMem x t (F.condCell n t p.val) = true ∧ F.writeCell n t p.val = a.val :=
    (eval_balanced_svOrPair_eq_true _ _ _).trans <|
      exists_congr fun p => (eval_svProcLeaf_eq_true F x ht p).1
  have hval : tree.eval interpretation mem 1 = true ↔
      ∃ p : Fin (F.numProcs n), F.active n t p.val = true ∧
        F.evalMem x t (F.condCell n t p.val) = true ∧ F.writeCell n t p.val = a.val ∧
        evalBoolOp (F.valOp n t p.val)
          (F.evalMem x t (F.arg1 n t p.val)) (F.evalMem x t (F.arg2 n t p.val)) = true :=
    (eval_balanced_svOrPair_eq_true _ _ _).trans <|
      exists_congr fun p => (eval_svProcLeaf_eq_true F x ht p).2
  have hev : (svCellCircuit F n t a).eval interpretation mem 0 =
      (tree.eval interpretation mem 1 ||
        (!(tree.eval interpretation mem 0) && F.evalMem x t a.val)) := by
    simp [svCellCircuit, svMuxFormula, tree, mem, Fin.append, Fin.addCases]
  rw [hev]
  dsimp only [UniformBoolCREWFamily.evalMem]
  cases hfind : (List.range (F.numProcs n)).find? fun p =>
      F.active n t p && F.evalMem x t (F.condCell n t p) && decide (F.writeCell n t p = a.val) with
  | some p =>
    have hp_mem : p < F.numProcs n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hp_cond := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_cond
    have hany_t : tree.eval interpretation mem 0 = true :=
      hany.mpr ⟨⟨p, hp_mem⟩, hp_cond.1.1, hp_cond.1.2, hp_cond.2⟩
    rw [hany_t, Bool.not_true, Bool.false_and, Bool.or_false, Bool.eq_iff_iff, hval]
    refine ⟨?_, fun h => ⟨⟨p, hp_mem⟩, hp_cond.1.1, hp_cond.1.2, hp_cond.2, h⟩⟩
    rintro ⟨q, hqa, hqc, hqw, hqv⟩
    have hqp : q.val = p := hdisj n x t ht q.val p q.isLt hp_mem hqa hqc hp_cond.1.1 hp_cond.1.2
      (hqw.trans hp_cond.2.symm)
    exact hqp ▸ hqv
  | none =>
    have hno : ∀ p : Fin (F.numProcs n), ¬ (F.active n t p.val = true ∧
        F.evalMem x t (F.condCell n t p.val) = true ∧ F.writeCell n t p.val = a.val) :=
      fun p h => by
        have hne := List.find?_eq_none.mp hfind p.val (List.mem_range.mpr p.isLt)
        simp only [h.1, h.2.1, h.2.2, decide_true, Bool.and_self] at hne
        exact absurd trivial hne
    have hany_f : tree.eval interpretation mem 0 = false :=
      Bool.eq_false_iff.mpr fun h => by
        obtain ⟨p, hp⟩ := hany.mp h
        exact hno p hp
    have hval_f : tree.eval interpretation mem 1 = false :=
      Bool.eq_false_iff.mpr fun h => by
        obtain ⟨p, h1, h2, h3, _⟩ := hval.mp h
        exact hno p ⟨h1, h2, h3⟩
    rw [hany_f, hval_f, Bool.not_false, Bool.true_and, Bool.false_or]

private def svStageCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n t : ℕ) :
    Circuit signature (F.memCells n) (F.memCells n) :=
  Circuit.pi fun a : Fin (F.memCells n) => svCellCircuit F n t a

private theorem size_svStageCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n t : ℕ) :
    (svStageCircuit F n t).size =
      F.memCells n * (2 * F.numProcs n + 2 * (F.numProcs n - 1) + 3) := by
  simp [svStageCircuit, Circuit.size_pi, size_svCellCircuit]

@[local circuit_bound]
private theorem depth_svStageCircuit_le {k : ℕ} (F : UniformBoolCREWFamily k) (n t : ℕ) :
    (svStageCircuit F n t).depth ≤ Nat.clog 2 (F.numProcs n) + 5 := by
  circuit_bound [svStageCircuit]

private theorem gateOutputs_svStageCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n t : ℕ) :
    (svStageCircuit F n t).GateOutputs :=
  GateOutputs.pi fun a => gateOutputs_svCellCircuit F n t a

private def svInitCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n : ℕ) :
    Circuit signature n (F.memCells n) :=
  (Circuit.wiring signature fun a : Fin (F.memCells n) =>
      if h : a.val < n then Fin.castAdd 1 ⟨a.val, h⟩ else Fin.natAdd n 0).comp
    ((Circuit.id signature n).append (Formula.const F.scratchInit).toCircuit)

private theorem size_svInitCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n : ℕ) :
    (svInitCircuit F n).size = 1 := by
  simp [svInitCircuit]

@[local circuit_bound]
private theorem depth_svInitCircuit_le {k : ℕ} (F : UniformBoolCREWFamily k) (n : ℕ) :
    (svInitCircuit F n).depth ≤ 1 := by
  circuit_bound [svInitCircuit]

private theorem eval_svInitCircuit {k n : ℕ} (F : UniformBoolCREWFamily k) (x : BitString n) :
    (svInitCircuit F n).eval interpretation x =
      fun a : Fin (F.memCells n) => F.evalMem x 0 a.val := by
  funext a
  simp only [svInitCircuit, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Function.comp_apply, UniformBoolCREWFamily.evalMem]
  split_ifs with h
  · simp [Fin.append, Fin.addCases, h]
  · simp

private def svCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n : ℕ) : Circuit signature n 1 :=
  (Circuit.wiring signature fun _ : Fin 1 => ⟨F.outCell n, F.outCell_lt n⟩).comp
    ((Circuit.stepChain (svStageCircuit F n) (F.numStages n)).comp (svInitCircuit F n))

private theorem eval_svCircuit_eq {k : ℕ} (F : UniformBoolCREWFamily k) (hdisj : F.DisjointWrites)
    {n : ℕ} (x : BitString n) :
    (svCircuit F n).eval interpretation x 0 = F.evalMem x (F.numStages n) (F.outCell n) := by
  have hchain : ∀ t ≤ F.numStages n,
      (Circuit.stepChain (svStageCircuit F n) t).eval interpretation
        ((svInitCircuit F n).eval interpretation x) = fun a => F.evalMem x t a.val := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [eval_stepChain_zero, eval_svInitCircuit]
    | succ t ih =>
      intro ht
      rw [eval_stepChain_succ, ih (by omega)]
      funext a
      simpa [svStageCircuit] using eval_svCellCircuit F hdisj x (by omega) a
  simp only [svCircuit, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
    hchain (F.numStages n) le_rfl]

private theorem depth_svCircuit_le {k : ℕ} (F : UniformBoolCREWFamily k) :
    ∃ C : ℕ, ∀ n : ℕ, (svCircuit F n).depth ≤ C * (Nat.log 2 n + 1) ^ (k + 1) := by
  obtain ⟨A, d, hP_poly⟩ := polynomiallyBounded_iff_le.mp F.poly_numProcs
  set Bp := Nat.size (A + 1) + d + 2
  set C := (F.stageConst + 1) * (Bp + 5) + 1
  refine ⟨C, fun n => ?_⟩
  have hdepth : (svCircuit F n).depth ≤
      1 + F.numStages n * (Nat.clog 2 (F.numProcs n) + 5) := by
    have hstep := depth_stepChain_le (svStageCircuit F n) (t := F.numStages n)
      (fun s _ => depth_svStageCircuit_le F n s)
    circuit_bound [svCircuit]
  set logN := Nat.log 2 n + 1
  have hlog_pos : 1 ≤ logN := Nat.succ_pos _
  have hclog_le : Nat.clog 2 (F.numProcs n) ≤ Bp * logN := by
    have hA : A < 2 ^ Nat.size (A + 1) := (Nat.lt_succ_self A).trans (Nat.lt_size_self _)
    have hP_lt : F.numProcs n < 2 ^ (Nat.size (A + 1) + d * logN) :=
      (hP_poly n).trans_lt (by
        dsimp only [logN]
        nat_log)
    have hsz : (F.numProcs n).size ≤ Nat.size (A + 1) + d * logN := Nat.size_le.mpr hP_lt
    have hcl : Nat.clog 2 (F.numProcs n) ≤ (F.numProcs n).size :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_size_self _).le
    dsimp only [Bp]
    nlinarith
  have hT_le : F.numStages n ≤ F.stageConst * logN ^ k := F.numStages_le n
  have hmul : F.numStages n * (Nat.clog 2 (F.numProcs n) + 5) ≤
      (F.stageConst * (Bp + 5)) * logN ^ (k + 1) :=
    (Nat.mul_le_mul hT_le (by nlinarith : Nat.clog 2 (F.numProcs n) + 5 ≤ (Bp + 5) * logN)).trans_eq
      (by
        rw [pow_succ]
        ring)
  have h1_le : 1 ≤ logN ^ (k + 1) := Nat.one_le_pow (k + 1) logN hlog_pos
  have hC : F.stageConst * (Bp + 5) + 1 ≤ C := by
    dsimp only [C]
    nlinarith
  nlinarith

private theorem linearSpaceCodeOn_svOpFormula {α : Type} {enc : α ↪ List Bool}
    {P : α → Prop} {n : α → ℕ}
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length)
    {op : α → Op} (hop : ComputableInSpaceWithOutput op enc encOp fun a => (enc a).length)
    {w₁ w₂ : (a : α) → P a → Fin (n a)} {f₁ f₂ : α → ℕ}
    (hf₁ : ComputableInSpaceWithOutput f₁ enc encNat fun a => (enc a).length)
    (hf₂ : ComputableInSpaceWithOutput f₂ enc encNat fun a => (enc a).length)
    (heq₁ : ∀ a (h : P a), f₁ a = (w₁ a h).val)
    (heq₂ : ∀ a (h : P a), f₂ a = (w₂ a h).val) :
    LinearSpaceCodeOn P (fun a h => (svOpFormula (op a) (w₁ a h) (w₂ a h)).toCircuit)
      enc encOp := by
  have h1 : ∀ {Q : α → Prop} (hQ : ∀ a, Q a → P a),
      LinearSpaceCodeOn Q (fun a h => (Formula.input (σ := signature) (w₁ a (hQ a h))).toCircuit)
        enc encOp := fun hQ =>
    LinearSpaceCodeOn.formula_input (fun a h => w₁ a (hQ a h)) hn f₁ hf₁
      (fun a h => heq₁ a (hQ a h))
  have h2 : ∀ {Q : α → Prop} (hQ : ∀ a, Q a → P a),
      LinearSpaceCodeOn Q (fun a h => (Formula.input (σ := signature) (w₂ a (hQ a h))).toCircuit)
        enc encOp := fun hQ =>
    LinearSpaceCodeOn.formula_input (fun a h => w₂ a (hQ a h)) hn f₂ hf₂
      (fun a h => heq₂ a (hQ a h))
  refine (LinearSpaceCodeOn.dite (by space : ComputableInSpaceWithOutput
      (fun a => decide (op a = .const false)) enc encBool fun a => (enc a).length)
    (LinearSpaceCodeOn.formula_const false hn)
    (LinearSpaceCodeOn.dite (by space : ComputableInSpaceWithOutput
        (fun a => decide (op a = .const true)) enc encBool fun a => (enc a).length)
      (LinearSpaceCodeOn.formula_const true hn)
      (LinearSpaceCodeOn.dite (by space : ComputableInSpaceWithOutput
          (fun a => decide (op a = .not)) enc encBool fun a => (enc a).length)
        ((h1 fun _ h => h.1.1.1).formula_not)
        (LinearSpaceCodeOn.dite (by space : ComputableInSpaceWithOutput
            (fun a => decide (op a = .and)) enc encBool fun a => (enc a).length)
          ((h1 fun _ h => h.1.1.1.1).formula_and (h2 fun _ h => h.1.1.1.1))
          ((h1 fun _ h => h.1.1.1.1).formula_or (h2 fun _ h => h.1.1.1.1)))))).of_code_eq
    fun a _ => ?_
  cases op a with
  | const c => cases c <;> rfl
  | not => rfl
  | and => rfl
  | or => rfl

private theorem linearSpaceCodeOn_svProcLeaf {k : ℕ} (F : UniformBoolCREWFamily k) :
    LinearSpaceCodeOn
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        ((True ∧ q.1.1.2 < F.numStages q.1.1.1) ∧ q.1.2 < F.memCells q.1.1.1) ∧
          q.2 < F.numProcs q.1.1.1)
      (fun q _ => svProcLeaf F q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encNat encNat) encNat) encNat) encOp := by
  let encQ := encProd (encProd (encProd encNat encNat) encNat) encNat
  let Pq : ((ℕ × ℕ) × ℕ) × ℕ → Prop := fun q =>
    ((True ∧ q.1.1.2 < F.numStages q.1.1.1) ∧ q.1.2 < F.memCells q.1.1.1) ∧
      q.2 < F.numProcs q.1.1.1
  let svC (q : ((ℕ × ℕ) × ℕ) × ℕ) (c : ℕ) : Fin (F.memCells q.1.1.1) :=
    svCell (F.memCells q.1.1.1) (memCells_pos F q.1.1.1) c
  have hM : ComputableInSpaceWithOutput (fun q : ((ℕ × ℕ) × ℕ) × ℕ => F.memCells q.1.1.1)
      encQ encNat fun q => (encQ q).length :=
    budget_comp_linear F.inSpace_memCells (by space)
  have hidx : ComputableInSpaceWithOutput
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => CREWIndex.mk q.1.1.1 q.1.1.2 q.2)
      encQ encCREWIndex fun q => (encQ q).length :=
    encCREWIndex_mk_budget (by space) (by space) (by space)
  have hact := budget_comp_linear F.inSpace_active hidx
  have hwc := budget_comp_linear F.inSpace_writeCell hidx
  let cond : ((ℕ × ℕ) × ℕ) × ℕ → Bool :=
    fun q => F.active q.1.1.1 q.1.1.2 q.2 && decide (F.writeCell q.1.1.1 q.1.1.2 q.2 = q.1.2)
  have hcond_in : ComputableInSpaceWithOutput cond encQ encBool fun q => (encQ q).length := by
    space [cond]
  have hcin : LinearSpaceCodeOn (fun q => Pq q ∧ cond q = true)
      (fun q _ => (Formula.input (σ := signature)
        (svC q (F.condCell q.1.1.1 q.1.1.2 q.2))).toCircuit) encQ encOp :=
    LinearSpaceCodeOn.formula_input _ hM _ (budget_comp_linear F.inSpace_condCell hidx) fun q h =>
      by simp only [svC, svCell_eq (memCells_pos F q.1.1.1) (F.cells_lt _ _ _ h.1.1.1.2 h.1.2).1]
  have hop : LinearSpaceCodeOn (fun q => Pq q ∧ cond q = true)
      (fun q _ => (svOpFormula (F.valOp q.1.1.1 q.1.1.2 q.2)
        (svC q (F.arg1 q.1.1.1 q.1.1.2 q.2)) (svC q (F.arg2 q.1.1.1 q.1.1.2 q.2))).toCircuit)
      encQ encOp :=
    linearSpaceCodeOn_svOpFormula hM (budget_comp_linear F.inSpace_valOp hidx)
      (budget_comp_linear F.inSpace_arg1 hidx) (budget_comp_linear F.inSpace_arg2 hidx)
      (fun q h => by
        simp only [svC, svCell_eq (memCells_pos F q.1.1.1)
          (F.cells_lt _ _ _ h.1.1.1.2 h.1.2).2.2.1])
      (fun q h => by
        simp only [svC, svCell_eq (memCells_pos F q.1.1.1)
          (F.cells_lt _ _ _ h.1.1.1.2 h.1.2).2.2.2])
  have htrue := LinearSpaceCodeOn.append arity_le_two hcin (hcin.formula_and hop)
  have hfalse : LinearSpaceCodeOn (fun q => Pq q ∧ cond q = false)
      (fun q _ => svFalsePair (F.memCells q.1.1.1)) encQ encOp :=
    LinearSpaceCodeOn.append arity_le_two
      (LinearSpaceCodeOn.formula_const false hM) (LinearSpaceCodeOn.formula_const false hM)
  refine (LinearSpaceCodeOn.dite hcond_in htrue hfalse).of_code_eq fun q _ => ?_
  dsimp only [svProcLeaf, cond]
  split_ifs <;> rfl

private theorem linearSpaceCodeOn_svCellCircuit {k : ℕ} (F : UniformBoolCREWFamily k) :
    LinearSpaceCodeOn
      (fun p : (ℕ × ℕ) × ℕ =>
        (True ∧ p.1.2 < F.numStages p.1.1) ∧ p.2 < F.memCells p.1.1)
      (fun p h => svCellCircuit F p.1.1 p.1.2 ⟨p.2, h.2⟩)
      (encProd (encProd encNat encNat) encNat) encOp := by
  let encP := encProd (encProd encNat encNat) encNat
  let Pp : (ℕ × ℕ) × ℕ → Prop := fun p =>
    (True ∧ p.1.2 < F.numStages p.1.1) ∧ p.2 < F.memCells p.1.1
  have hM : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ) × ℕ => F.memCells p.1.1)
      encP encNat fun p => (encP p).length :=
    budget_comp_linear F.inSpace_memCells (by space)
  have hP : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ) × ℕ => F.numProcs p.1.1)
      encP encNat fun p => (encP p).length :=
    budget_comp_linear F.inSpace_numProcs (by space)
  have hIn (m : ℕ) (i : Fin m) : LinearSpaceCodeOn Pp
      (fun _ _ => (Formula.input (σ := signature) i).toCircuit) encP encOp :=
    LinearSpaceCodeOn.formula_input (fun _ _ => i) (budget_const m) (fun _ => i.val)
      (budget_const i.val) (fun _ _ => rfl)
  have horPair : LinearSpaceCodeOn Pp (fun _ _ => svOrPair) encP encOp :=
    LinearSpaceCodeOn.append arity_le_two
      ((hIn 4 0).formula_or (hIn 4 2)) ((hIn 4 1).formula_or (hIn 4 3))
  have hfalsePair : LinearSpaceCodeOn Pp (fun p _ => svFalsePair (F.memCells p.1.1)) encP encOp :=
    LinearSpaceCodeOn.append arity_le_two
      (LinearSpaceCodeOn.formula_const false hM) (LinearSpaceCodeOn.formula_const false hM)
  have hbal := LinearSpaceCodeOn.balanced arity_le_two hP horPair hfalsePair
    (leaf := fun p _ j => svProcLeaf F p.1.1 p.1.2 p.2 j.val)
    (linearSpaceCodeOn_svProcLeaf F)
    (fun _ _ _ _ => by simp only [size_svProcLeaf])
    (fun _ _ => gateOutputs_svOrPair)
  have hmux : LinearSpaceCodeOn Pp (fun _ _ => svMuxFormula.toCircuit) encP encOp :=
    (hIn 3 1).formula_or ((hIn 3 0).formula_not.formula_and (hIn 3 2))
  have ha : LinearSpaceCodeOn Pp
      (fun p h => (Formula.input (σ := signature) (⟨p.2, h.2⟩ : Fin (F.memCells p.1.1))).toCircuit)
      encP encOp :=
    LinearSpaceCodeOn.formula_input _ hM (fun p => p.2) (by space) (fun _ _ => rfl)
  exact LinearSpaceCodeOn.comp arity_le_two hmux (LinearSpaceCodeOn.append arity_le_two hbal ha)

private theorem linearSpaceCode_svInitCircuit {k : ℕ} (F : UniformBoolCREWFamily k) :
    LinearSpaceCode (svInitCircuit F) encNat encOp :=
  LinearSpaceCodeOn.comp arity_le_two
    (LinearSpaceCodeOn.wiring _ (by space) F.inSpace_memCells
      (fun p => if p.2 < p.1 then p.2 else p.1) (by space)
      (fun _ _ a => by split_ifs <;> rfl))
    (LinearSpaceCodeOn.append arity_le_two
      (LinearSpaceCodeOn.id (by space))
      (LinearSpaceCodeOn.formula_const F.scratchInit (by space)))

private theorem computableInLogSpace_svCircuit {k : ℕ} (F : UniformBoolCREWFamily k) :
    ComputableInLogSpace (fun n => (⟨n, svCircuit F n⟩ : Σ n, Circuit signature n 1))
      encUnary (encCircuit 1) := by
  have hstage : LinearSpaceCodeOn (fun p : ℕ × ℕ => True ∧ p.2 < F.numStages p.1)
      (fun p _ => svStageCircuit F p.1 p.2) (encProd encNat encNat) encOp :=
    LinearSpaceCodeOn.pi_uniform arity_le_two
      (budget_comp_linear F.inSpace_memCells (by space))
      (linearSpaceCodeOn_svCellCircuit F)
      (fun _ _ _ _ => by simp only [size_svCellCircuit])
  have hchain : LinearSpaceCode (fun n => Circuit.stepChain (svStageCircuit F n) (F.numStages n))
      encNat encOp :=
    LinearSpaceCodeOn.stepChain arity_le_two F.inSpace_numStages hstage
      (fun _ _ _ _ => by simp only [size_svStageCircuit])
      (fun n _ s _ => gateOutputs_svStageCircuit F n s)
  have hwiring : LinearSpaceCode
      (fun n => Circuit.wiring signature fun _ : Fin 1 => ⟨F.outCell n, F.outCell_lt n⟩)
      encNat encOp :=
    LinearSpaceCodeOn.wiring _ F.inSpace_memCells (budget_const 1)
      (fun p => F.outCell p.1) (budget_comp_linear F.inSpace_outCell (by space))
      (fun _ _ _ => rfl)
  have hlsc : LinearSpaceCode (svCircuit F) encNat encOp :=
    LinearSpaceCodeOn.comp arity_le_two hwiring
      (LinearSpaceCodeOn.comp arity_le_two hchain (linearSpaceCode_svInitCircuit F))
  have hpoly_T : PolynomiallyBounded F.numStages := by
    have hdom : PolynomiallyBounded fun n => F.stageConst * (n + 1) ^ k := by fun_prop
    refine hdom.mono_of_le fun n => (F.numStages_le n).trans ?_
    exact Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_le_self 2 n) 1) k)
  have hpoly_size : PolynomiallyBounded fun n => (svCircuit F n).size := by
    have hM_p := F.poly_memCells
    have hP_p := F.poly_numProcs
    have hdom : PolynomiallyBounded fun n =>
        1 + F.numStages n * (F.memCells n * (4 * F.numProcs n + 3)) := by fun_prop
    refine hdom.mono_of_le fun n => ?_
    rw [svCircuit, Circuit.size_comp, Circuit.size_wiring, Nat.add_zero, Circuit.size_comp,
      size_svInitCircuit, Circuit.size_stepChain _ (fun s _ => size_svStageCircuit F n s)]
    exact Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) _
  exact hlsc.computableInLogSpace hpoly_size

end StockmeyerVishkin

/-- **Static-addressing 1-bit Boolean `CREW`-to-`LogspaceUniformNC (k + 1)` compilation** (the
write-resolution OR-tree depth-expansion step, after [StockmeyerVishkin1984] and [Vollmer1999],
Chapter 4): every `L`-uniform polynomial-processor static-addressing 1-bit Boolean `CREW` schedule
family (fixed addresses `condCell`, `writeCell`, `arg1`, `arg2` per `(n, t, p)`) running in
`O((log₂ n)^k)` write-conflict-free stages decides a language in `LogspaceUniformNC (k + 1)`. Full
word-width indirect-addressing PRAM simulation is outside the scope of this theorem. -/
theorem mem_LUniformNC_succ_of_uniformBoolCREWFamily {k : ℕ} (F : UniformBoolCREWFamily k)
    (hdisj : F.DisjointWrites) :
    F.language ∈ LogspaceUniformNC (k + 1) := by
  obtain ⟨C, hC⟩ := depth_svCircuit_le F
  refine ⟨svCircuit F, computableInLogSpace_svCircuit F, C, fun n => ⟨fun x => ?_, hC n⟩⟩
  funext j
  fin_cases j
  change (svCircuit F n).eval interpretation x 0 = F.language.slice n x
  rw [Bool.eq_iff_iff, eval_svCircuit_eq F hdisj x, Language.slice_eq_true_iff]
  dsimp only [UniformBoolCREWFamily.language, Set.mem_ofPred_eq]
  have hcongr : ∀ {m : ℕ} (y : BitString m) (hm : m = n),
      (∀ i : Fin m, y i = x ⟨i.val, hm ▸ i.isLt⟩) →
      (F.evalMem x (F.numStages n) (F.outCell n) = true ↔
        F.evalMem y (F.numStages m) (F.outCell m) = true) := by
    intro m y hm hy
    subst hm
    have hxy : y = x := funext hy
    rw [hxy]
  exact hcongr (fun i : Fin (List.ofFn x).length => (List.ofFn x)[i.val]) List.length_ofFn
    fun i => by simp

end Cslib.Circuits.Boolean.ParallelMSF
