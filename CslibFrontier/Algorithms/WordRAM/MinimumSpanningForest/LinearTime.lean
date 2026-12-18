/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.DecisionTree.Canonical
public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.OptimalMSF.Driver
import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Linear
import CslibFrontier.Tactic.StrideOmega

/-!
# Linear-Time Word-Sized Natural-Weight Minimum Spanning Forest and Tree on the Word RAM

Unregistered word-sized natural-weight Word-RAM Minimum Spanning Forest (`O(m + n + 1)`) and
connected Minimum Spanning Tree (`O(m + 1)`) composition toward #8624, combining:

1. The linear comparison-tree complexity bound `T*(m, n) = O(m)` (Theorem 4.1 of
   [KhannaPuttermanSong2026]), lifted to canonical bitmask optimal depth `optDepthMN` via
   `optDepthMN_le_of_freeM`.
2. The Pettie–Ramachandran deterministic Word-RAM driver (`optimalMSF_wordRAM_spec`, with
   `isMST_toSimpleGraph_of_isMinSpanningForest` for the simple-graph specialization), a word-sized
   natural-weight step towards Theorem 5.8 of [PettieRamachandran2002], quoted as Theorem 2.6 of
   [KhannaPuttermanSong2026].

As in the OptimalMSF driver, the execution model is a single fixed, width-blind
(`¬prog.ReadsWidth`), random-free (`prog.IsRandFree`) standard-basis Word-RAM program
`prog : Program .standard r` under `ExecutesList`, taking `Kruskal.encode` input and emitting
`Kruskal.encodeEdges msfEs` on `WeightedEdge n ℕ` with word-representable natural weights (allowing
ties) whenever `w` satisfies `Fits w (optimalMSFWordBound n m)` and `Fits w` on edge weights (any
larger word width `w` is allowed, with an additive `+ 1` for empty or small inputs). Because the
endpoint operates on word-sized natural weights with `Fits w e.weight` rather than enforcing an
opaque-key comparison-only interface, this realization does not yet discharge Theorem 1.1 or
Corollary 4.2 of [KhannaPuttermanSong2026] (whose Section 1 distinguishes opaque real weights
accessed only through pairwise comparisons from word-sized integer Word-RAM bounds); the
comparison-only opaque-key objective and Remark 2.7's pointer-machine realization remain open in
#8624.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.exists_optDepthMN_le_linear`: uniform linear
  decision-tree depth bound `∃ C, ∀ m n, optDepthMN m n ≤ C * m`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.linearMSF_wordRAM_spec`: general multigraph
  word-sized natural-weight Word-RAM MSF in `O(m + n + 1)` instructions (`IsMinSpanningForest`,
  toward #8624).
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.linearMSF_connected_multigraph_wordRAM_spec`:
  connected multigraph word-sized natural-weight Word-RAM MST in `O(m + 1)` instructions
  (`IsMinSpanningForest` and `(toSimpleGraph msfEs).IsTree`, toward #8624).
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.linearMSF_simpleGraph_isMST_spec`: connected
  simple-graph word-sized natural-weight Word-RAM MST in `O(m + 1)` instructions
  (`IsMinSpanningForest` and `SimpleGraph.IsMST`, toward #8624).

## References

* [KhannaPuttermanSong2026]: Sanjeev Khanna, Aaron Putterman, and Junkai Song, "A Deterministic
  Linear Time Algorithm for Minimum Spanning Tree", 2026, Section 1 (p. 1, Theorem 1.1), Section 2
  (p. 12, Theorem 2.6 and Remark 2.7), and Section 4 (p. 25, Theorem 4.1 and Corollary 4.2).
* [PettieRamachandran2002]: Seth Pettie and Vijaya Ramachandran, "An Optimal Minimum Spanning Tree
  Algorithm", *JACM* 49(1), 2002, Section 5.1 (pp. 25–27, Theorem 5.8).
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM
open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.WordRAM.Kruskal
open Cslib.Query.MinimumSpanningForest

/-- Uniform linear upper bound on Pettie–Ramachandran's optimal comparison decision-tree depth
([KhannaPuttermanSong2026], Theorem 4.1, §4 p. 25, #8624): there exists an absolute constant
`C : ℕ` such that `optDepthMN m n ≤ C * m` for all `m, n : ℕ`. -/
theorem exists_optDepthMN_le_linear :
    ∃ C : ℕ, ∀ m n : ℕ, optDepthMN m n ≤ C * m := by
  obtain ⟨C, hC⟩ := Cslib.Query.exists_msf_program_countQueries_le
  refine ⟨C, fun m n => optDepthMN_le_of_freeM m n (C * ·)
    (fun _ _ h => Nat.mul_le_mul_left C h)
    (fun ends => Classical.choose (hC ends Finset.univ))
    (fun ends _ π => (Classical.choose_spec (hC ends Finset.univ)
      (π : Fin _ → Fin _) π.injective).1)
    (fun ends _ π => ?_)⟩
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (Classical.choose_spec (hC ends Finset.univ) (π : Fin _ → Fin _) π.injective).2

/-- **Word-sized natural-weight `O(m + n + 1)` Word-RAM Minimum Spanning Forest** (combining
`exists_optDepthMN_le_linear` from [KhannaPuttermanSong2026] Theorem 4.1 with
`optimalMSF_wordRAM_spec`, a step towards [PettieRamachandran2002] Theorem 5.8; #8624): there exists
a fixed, width-blind (`¬prog.ReadsWidth`), random-free (`prog.IsRandFree`) standard-basis Word-RAM
program `prog : Program .standard r` and a universal constant `C : ℕ` such that for every vertex
count `n : ℕ`, every weighted undirected multigraph `es : List (WeightedEdge n ℕ)`
(`m = es.length`), and every word width `w : ℕ` satisfying `Fits w (optimalMSFWordBound n m)` and
`∀ e ∈ es, Fits w e.weight`, running `prog` from `State.init (Kruskal.encode es)` halts in
`steps ≤ C * (m + n + 1)` instructions (`ExecutesList`), outputting `Kruskal.encodeEdges msfEs`
for a minimum spanning forest `msfEs` of `es` (`IsMinSpanningForest es msfEs`). Logarithmic word
width suffices for the workspace threshold `optimalMSFWordBound n m`, with natural edge weights
fitting a word (`Fits w e.weight`, allowing ties) rather than an opaque-key comparison-only
interface; any larger width `w` is allowed, while comparison-only Theorem 1.1 / Corollary 4.2
remains open in #8624. -/
theorem linearMSF_wordRAM_spec :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (n : ℕ) (es : List (WeightedEdge n ℕ)) (w : ℕ),
        (∀ e ∈ es, Fits w e.weight) →
        Fits w (optimalMSFWordBound n es.length) →
        ∃ steps : ℕ, ∃ msfEs : List (WeightedEdge n ℕ),
          ExecutesList w prog (State.init (Kruskal.encode es))
            (Kruskal.encodeEdges msfEs) steps ∧
          IsMinSpanningForest es msfEs ∧
          steps ≤ C * (es.length + n + 1) := by
  obtain ⟨C₁, hdepth⟩ := exists_optDepthMN_le_linear
  obtain ⟨r, C₀, prog, hnw, hrf, hspec⟩ := optimalMSF_wordRAM_spec
  refine ⟨r, C₀ * (C₁ + 1), prog, hnw, hrf, fun n es w hw_fit hfit => ?_⟩
  obtain ⟨steps, msfEs, hex, hmsf, hst⟩ := hspec n es w hw_fit hfit
  refine ⟨steps, msfEs, hex, hmsf, hst.trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left C₀
    (by stride_omega [hdepth es.length n, Nat.succ_mul C₁ (es.length + n + 1)])

/-- **Word-sized natural-weight `O(m + 1)` Word-RAM Minimum Spanning Tree on connected
multigraphs** (word-sized natural-weight realization toward #8624, without an opaque-key
comparison-only interface): for every weighted undirected multigraph `es : List (WeightedEdge n ℕ)`
(`m = es.length`) whose induced simple graph `toSimpleGraph es` is connected, and every word width
`w : ℕ` satisfying `Fits w (optimalMSFWordBound n m)` and `∀ e ∈ es, Fits w e.weight`, `prog`
computes `Kruskal.encodeEdges msfEs` in `steps ≤ C * (m + 1)` instructions, certifying both
`IsMinSpanningForest es msfEs` and `(toSimpleGraph msfEs).IsTree` (so `n ≤ m + 1` eliminates the
`+ n` vertex overhead). -/
theorem linearMSF_connected_multigraph_wordRAM_spec :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (n : ℕ) (es : List (WeightedEdge n ℕ)) (w : ℕ),
        (toSimpleGraph es).Connected →
        (∀ e ∈ es, Fits w e.weight) →
        Fits w (optimalMSFWordBound n es.length) →
        ∃ steps : ℕ, ∃ msfEs : List (WeightedEdge n ℕ),
          ExecutesList w prog (State.init (Kruskal.encode es))
            (Kruskal.encodeEdges msfEs) steps ∧
          IsMinSpanningForest es msfEs ∧
          (toSimpleGraph msfEs).IsTree ∧
          steps ≤ C * (es.length + 1) := by
  classical
  obtain ⟨r, C, prog, hnw, hrf, hspec⟩ := linearMSF_wordRAM_spec
  refine ⟨r, 2 * C, prog, hnw, hrf, fun n es w hconn hw_fit hfit => ?_⟩
  obtain ⟨steps, msfEs, hex, hmsf, hst⟩ := hspec n es w hw_fit hfit
  have hmax : Maximal (fun H => H ≤ toSimpleGraph es ∧ H.IsAcyclic) (toSimpleGraph msfEs) :=
    hmsf.1.toSimpleGraph_maximal_isAcyclic
  have htree : (toSimpleGraph msfEs).IsTree :=
    (hconn.maximal_le_isAcyclic_iff_isTree hmax.prop.1).mp hmax
  have hn_le : n ≤ es.length + 1 := by
    have htree_card : (toSimpleGraph msfEs).edgeFinset.card + 1 = Fintype.card (Fin n) := by
      convert htree.card_edgeFinset
    have hcard_eq : (toSimpleGraph msfEs).edgeFinset.card = msfEs.length :=
      hmsf.1.2.1.card_edgeFinset_toSimpleGraph
    have hlen_le : msfEs.length ≤ es.length := hmsf.1.1.length_le
    rw [Fintype.card_fin] at htree_card
    omega
  refine ⟨steps, msfEs, hex, hmsf, htree, hst.trans ?_⟩
  stride_omega [show (2 * C) * (es.length + 1) = C * (2 * (es.length + 1)) by ac_rfl]

/-- **Word-sized natural-weight `O(m + 1)` Word-RAM Minimum Spanning Tree on connected simple
graphs** (specializing `linearMSF_connected_multigraph_wordRAM_spec` via
`isMST_toSimpleGraph_of_isMinSpanningForest` toward #8624, without an opaque-key comparison-only
interface):
on connected `G : SimpleGraph (Fin n)` with `m = G.edgeFinset.card` edges and word-representable
natural weights `wt : Sym2 (Fin n) → ℕ` (allowing ties), for every word width `w : ℕ` satisfying
`Fits w (optimalMSFWordBound n m)` (logarithmic sufficient width, with any larger width allowed)
and `Fits w e.weight` on edges of `G`, the width-blind, random-free standard-basis program `prog`
computes `Kruskal.encodeEdges msfEs` in `steps ≤ C * (m + 1)` instructions, certifying both
`IsMinSpanningForest (graphEdges G wt) msfEs` and `G.IsMST wt (toSimpleGraph msfEs)`. -/
theorem linearMSF_simpleGraph_isMST_spec :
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
          steps ≤ C * (G.edgeFinset.card + 1) := by
  obtain ⟨r, C, prog, hnw, hrf, hspec⟩ := linearMSF_connected_multigraph_wordRAM_spec
  refine ⟨r, C, prog, hnw, hrf, fun n G _ wt w hconn hw_fit hfit => ?_⟩
  have hconn' : (toSimpleGraph (graphEdges G wt)).Connected := by
    rwa [toSimpleGraph_graphEdges]
  have hfit' : Fits w (optimalMSFWordBound n (graphEdges G wt).length) := by
    rwa [length_graphEdges]
  obtain ⟨steps, msfEs, hex, hmsf, _, hst⟩ := hspec n (graphEdges G wt) w hconn' hw_fit hfit'
  rw [length_graphEdges] at hst
  exact ⟨steps, msfEs, hex, hmsf, isMST_toSimpleGraph_of_isMinSpanningForest hconn hmsf, hst⟩

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
