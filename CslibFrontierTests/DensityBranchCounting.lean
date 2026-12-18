/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.FineGrained.DensityBranchCounting

/-! # Concrete threshold checks for density-branch model counting -/

namespace CslibFrontierTests.DensityBranchCounting

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.DensityBranchCounting Turing.MultiTapeTM

-- `λ = ⌈log₂ n⌉` and `ν = ⌈log₂ λ⌉`: `ν = 0` below three variables, then `1, 2, 3, …`.
example : threshold 2 = 0 ∧ threshold 3 = 3 ∧ threshold 4 = 4 ∧ threshold 16 = 32 ∧
    threshold 20 = 60 ∧ threshold 256 = 768 ∧ threshold 257 = 1028 := by decide

/-- Four clauses on four variables: at the threshold, so the contraction branch. -/
def sparse : CNF ℕ := [[(0, true), (1, true)], [(1, false), (2, true)], [(2, false), (3, true)],
  [(3, false), (0, false)]]

example : sparse.length ≤ threshold sparse.numVars := by decide

/-- Three clauses on two variables: above the threshold `0`, so the dense branch. -/
def dense : CNF ℕ := [[(0, true), (1, true)], [(0, false), (1, true)], [(0, true), (1, false)]]

example : threshold dense.numVars < dense.length := by decide

/-- Checked witness for `DensityBranchCounting.exists_modelCounter 2` exercising both branches
(`sparse` at the threshold and `dense` above it), plus the empty formula and its
`sharpCountingExponent` time bound at `numVars = 0`. -/
example :
    ∃ (count T S : CNF ℕ → ℕ) (e : ℕ),
      ComputableInOWithOutput count encCNF encNat T S ∧
      count [] = 1 ∧ count sparse = 2 ∧ count dense = 1 ∧
      T [] ≤ ((encCNF ([] : CNF ℕ)).length + 1) ^ e := by
  obtain ⟨count, T, S, A, e, _, hcount, hcomp, _, hsharp, _, _⟩ := exists_modelCounter 2
  refine ⟨count, T, S, e, hcomp, ?_, ?_, ?_, ?_⟩
  · exact hcount [] (by decide)
  · rw [hcount sparse (by decide)]
    decide
  · rw [hcount dense (by decide)]
    decide
  · simpa [CNF.numVars, CNF.vars, SubexponentialSAT.sharpCountingExponent_zero] using hsharp []

end CslibFrontierTests.DensityBranchCounting
