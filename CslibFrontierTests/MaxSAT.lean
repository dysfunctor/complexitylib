/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.FineGrained.MaxSAT.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.ThresholdSearch

/-! # Exact MAX-SAT compilation and threshold bridge tests -/

namespace CslibFrontierTests.MaxSAT

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Complexity.MaxSAT
  Turing.MultiTapeTM

/-- Every assignment satisfies the first pair's exactly one clause and the tautology; the last
clause contributes one more unless `x₀` is false and `x₂` is true. -/
def sample : Instance :=
  ⟨3, [[(0, true)], [(0, false)], [(1, true), (1, false)], [], [(2, false), (0, true)]]⟩

/-- `encInstance` preserves the former pair wire layout `encProd encUnary encCNF`. -/
example (F : Instance) :
    encInstance F = encProd encUnary encCNF (F.numVars, F.clauses) := rfl

/-- `encQuery` preserves the former pair wire layout `encProd encInstance encUnary`. -/
example (q : Query) :
    encQuery q = encProd encInstance encUnary (q.inst, q.cutoff) := rfl

/-- `encQuery` preserves the expanded left-grouped wire layout
`encProd (encProd encUnary encCNF) encUnary`. -/
example (q : Query) :
    encQuery q =
      encProd (encProd encUnary encCNF) encUnary ((q.inst.numVars, q.inst.clauses), q.cutoff) :=
  rfl

example : score sample ![false, false, true] = 2 ∧
    score sample ![true, false, true] = 3 := by decide

example : thresholdCount sample 0 = 8 ∧ thresholdCount sample 2 = 8 ∧
    thresholdCount sample 3 = 6 ∧ thresholdCount sample 4 = 0 := by decide

example : (thresholdCircuit sample 3).satCount interpretation = 6 := by
  rw [satCount_thresholdCircuit]
  decide

-- An unused declared variable doubles every threshold count.
example : thresholdCount ⟨4, sample.clauses⟩ 3 = 12 := by decide

-- Empty formulas still count all declared assignments at cutoff zero.
example : thresholdCount ⟨2, []⟩ 0 = 4 ∧ thresholdCount ⟨2, []⟩ 1 = 0 := by decide
example : thresholdCount ⟨0, []⟩ 0 = 1 ∧ thresholdCount ⟨0, [[]]⟩ 1 = 0 := by decide

-- Repeated clauses carry multiplicity in the objective.
example : score ⟨1, [[(0, true)], [(0, true)]]⟩ ![true] = 2 ∧
    thresholdCount ⟨1, [[(0, true)], [(0, true)]]⟩ 2 = 1 := by decide

-- A reference outside the declared range reads false, preserving the specified total semantics.
example : thresholdCount ⟨1, [[(7, false)]]⟩ 1 = 2 ∧
    thresholdCount ⟨1, [[(7, true)]]⟩ 1 = 0 := by decide

-- The whole native counter, specialized to the checked nontrivial count.
example : ∃ (count : Query → ℕ) (A e b : ℕ), count ⟨sample, 3⟩ = 6 ∧
    ComputableInOWithOutput count encQuery encNat
      (fun q => 2 ^ (A * (workSize q.inst + 1) / Nat.sqrt (Nat.log 2 (workSize q.inst + 2))) *
        ((encQuery q).length + 1) ^ e)
      (fun q => ((encQuery q).length + 1) ^ b) := by
  obtain ⟨count, A, e, b, hspec, hinO⟩ := exists_thresholdCounter
  refine ⟨count, A, e, b, ?_, hinO⟩
  rw [hspec]
  decide

end CslibFrontierTests.MaxSAT

namespace CslibFrontierTests.MaxSATThresholdBridge

open Cslib Cslib.Complexity Cslib.Logic.PL

/-- The contradictory pair of unit clauses `x₀` and `¬x₀`. -/
def contra : CNF ℕ := [[(0, true)], [(0, false)]]

/-- Every variable of `contra` is declared when `n = 1`. -/
example : MaxSAT.maxClauseScore contra = MaxSAT.optimum ⟨1, contra⟩ :=
  MaxSAT.maxClauseScore_eq_optimum (by decide)

/-- Both optima of `contra` are `1`. -/
example : MaxSAT.maxClauseScore contra = 1 ∧ MaxSAT.optimum ⟨1, contra⟩ = 1 := by
  rw [← MaxSAT.maxClauseScore_eq_optimum (by decide), and_self]
  obtain ⟨-, ⟨σ, hσ⟩, hub⟩ := MaxSAT.maxClauseScore_spec contra
  have h1 : 1 ≤ contra.countP (Clause.eval fun _ => true) := by decide
  have h2 : contra.countP (Clause.eval σ) ≤ 1 := by
    cases h : σ 0 <;> simp [contra, Clause.eval, Literal.eval, h]
  have := hub fun _ => true
  omega

/-- Without declared variables, the undeclared variable reads `false`, so the optimum drops. -/
example : MaxSAT.optimum ⟨0, [[(0, true)]]⟩ < MaxSAT.maxClauseScore [[(0, true)]] := by
  have h0 : MaxSAT.optimum ⟨0, [[(0, true)]]⟩ = 0 := by decide
  have h1 := (MaxSAT.maxClauseScore_spec [[(0, true)]]).2.2 fun _ => true
  simp [Clause.eval, Literal.eval] at h1
  omega

end CslibFrontierTests.MaxSATThresholdBridge
