/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.GraphIsomorphism
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Data.Fintype.Perm

/-!
# Exhaustive graph isomorphism on dense inputs

`denseDecision n` is an executable Boolean function on `2 * n²` bits. Its input consists of
two adjacency matrices, each stored row by row. It rejects a matrix with a nonzero diagonal
or asymmetric entries, and otherwise tests every permutation of the `n` vertices. Thus its
truth table is the ordinary decision problem for pairs of simple graphs, with malformed
matrices rejected. This exhaustive computation is intended for unrestricted preprocessing
when synthesizing a nonuniform circuit family; no efficient running time is claimed for it.

`denseInput` writes the adjacency matrices of the library's edge-list graphs, using positions
in `Graph.distinctVertices`. The correctness theorem connects `denseDecision` to the existing
`Cslib.Complexity.GraphIsomorphism` problem, so repeated vertex declarations and edges outside
the declared vertices retain that problem's semantics.

## Main definitions

* `Cslib.Algorithms.Lean.GraphIsomorphism.denseAdj`: reading an adjacency entry.
* `Cslib.Algorithms.Lean.GraphIsomorphism.denseDecision`: exhaustive simple-graph isomorphism.
* `Cslib.Algorithms.Lean.GraphIsomorphism.denseInput`: two graphs as dense adjacency bits.

## Main results

* `Cslib.Algorithms.Lean.GraphIsomorphism.denseDecision_denseInput_eq_true_iff`: the dense
  decision agrees with the library's graph-isomorphism problem for graphs with `n` vertices.
-/

public section

namespace Cslib.Algorithms.Lean.GraphIsomorphism

open Complexity

variable {n : ℕ}

/-- Entry `(i, j)` of adjacency matrix `b`: the two matrices are consecutive blocks, and each
matrix is stored row by row. -/
@[expose]
def denseAdj (x : BitString (2 * (n * n))) (b : Fin 2) (i j : Fin n) : Bool :=
  BitString.block (BitString.block x b) i j

/-- Exhaustively decide simple-graph isomorphism on two `n × n` adjacency matrices. Matrices
with a nonzero diagonal or asymmetric entries are rejected. The finite existential enumerates
all vertex permutations; this is a truth-table generator for unrestricted preprocessing. -/
@[expose]
def denseDecision (n : ℕ) : BooleanFunction (2 * (n * n)) := fun x =>
  decide ((∀ b i, denseAdj x b i i = false) ∧
    (∀ b i j, denseAdj x b i j = denseAdj x b j i) ∧
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, denseAdj x 1 (σ i) (σ j) = denseAdj x 0 i j)

/-- The dense test accepts exactly two symmetric, zero-diagonal matrices related by a vertex
permutation. -/
theorem denseDecision_eq_true_iff (x : BitString (2 * (n * n))) :
    denseDecision n x = true ↔
      (∀ b i, denseAdj x b i i = false) ∧
      (∀ b i j, denseAdj x b i j = denseAdj x b j i) ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ i j, denseAdj x 1 (σ i) (σ j) = denseAdj x 0 i j :=
  decide_eq_true_iff

/-- The two `n × n` adjacency matrices of `G₀` and `G₁`, in that order, each stored row by row
through positions in its list of distinct declared vertices. The semantics theorem uses this
normalization when each graph has exactly `n` distinct declared vertices. -/
@[expose]
def denseInput (n : ℕ) (G₀ G₁ : Graph) : BitString (2 * (n * n)) :=
  BitString.blocksEquiv.symm fun b : Fin 2 =>
    BitString.blocksEquiv.symm fun i j : Fin n =>
      (if b = 0 then G₀ else G₁).adjIndex i j

/-- Reading a dense input recovers adjacency through declared-vertex positions. -/
@[simp]
theorem denseAdj_denseInput (G₀ G₁ : Graph) (b : Fin 2) (i j : Fin n) :
    denseAdj (denseInput n G₀ G₁) b i j = (if b = 0 then G₀ else G₁).adjIndex i j := by
  simp only [denseAdj, denseInput, BitString.block_blocksEquiv_symm]

/-- The exhaustive dense decision agrees with graph isomorphism on the library's edge-list
graphs, provided both have `n` distinct declared vertices. -/
theorem denseDecision_denseInput_eq_true_iff {G₀ G₁ : Graph}
    (h₀ : G₀.distinctVertices.length = n) (h₁ : G₁.distinctVertices.length = n) :
    denseDecision n (denseInput n G₀ G₁) = true ↔
      (⟨G₀, G₁⟩ : GraphIsomorphismInstance) ∈ Complexity.GraphIsomorphism := by
  subst n
  rw [denseDecision_eq_true_iff]
  have hdiag (b : Fin 2) (i : Fin G₀.distinctVertices.length) :
      denseAdj (denseInput _ G₀ G₁) b i i = false := by
    simp [Graph.adjIndex]
  have hsymm (b : Fin 2) (i j : Fin G₀.distinctVertices.length) :
      denseAdj (denseInput _ G₀ G₁) b i j =
        denseAdj (denseInput _ G₀ G₁) b j i := by
    rw [denseAdj_denseInput, denseAdj_denseInput, Bool.eq_iff_iff]
    simp only [Graph.adjIndex, Graph.adjBool_eq_true_iff]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  constructor
  · rintro ⟨_, _, σ, hσ⟩
    refine (mem_GraphIsomorphism_iff_exists_perm h₁).2 ⟨σ, fun i j => ?_⟩
    simpa only [denseAdj_denseInput, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      using hσ i j
  · intro h
    obtain ⟨σ, hσ⟩ := (mem_GraphIsomorphism_iff_exists_perm h₁).1 h
    refine ⟨hdiag, hsymm, σ, fun i j => ?_⟩
    simpa only [denseAdj_denseInput, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      using hσ i j

end Cslib.Algorithms.Lean.GraphIsomorphism
