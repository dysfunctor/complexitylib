/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.BooleanAnalysis.SparsePolyCounter.Core
public import CslibFrontier.Computability.PolyTime.BooleanAnalysis.SparsePolyCounter.Branching
public import CslibFrontier.Computability.PolyTime.CNF.GreedyParityContext
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heavy-branched sparse `𝔽₂` polynomial-system zero counter (§5.5, Theorem 2.2)

Uniform native heavy-branched sparse `𝔽₂` common-zero counter of §5.5 (*Proof of Theorem 2.2*,
pp. 38–39) and §6.3 parity-system wrapper (p. 43) of [OpenAI, *The Exponential Time Hypothesis is
False*][OpenAI2026ETH], parameterized over a Proposition 5.3 branch evaluator (`branchEval`).

Core executable checkers, input structures, metrics, and semantic exactness live in
`SparsePolyCounter.Core`; neutral-scope invariants, the `ReplacementDesign` bridge,
polynomial-time checker certificates, and heavy-branching invariants live in
`SparsePolyCounter.Branching`. This umbrella module re-exports both
and provides the native resource certificates (`guardedBranchCertificate`,
`guardedBranchingCertificate`, `sparsePolyCounterCertificate`) together with the §6.3
`GreedyContext` parity-system wrapper (`compileContextParityInput`, `countContextParity`,
`contextParityCertificate`), isolating the `GreedyParityContext` import at the leaf.

## Main definitions

* `guardedBranchCertificate`, `guardedBranchingCertificate`, `sparsePolyCounterCertificate`:
  uniform `NativeCertificate` witnesses for the guarded branch solver, heavy-branched fold, and
  top-level §5.5 counter.
* `compileContextParityInput`, `countContextParity`, `contextParityCertificate`: §6.3
  context-carrying CNF parity-system counter and `NativeCertificate` for `GreedyContext`.

## Main results

* `polyBounded_guardedBranchCertificate_space`, `guardedBranchCertificate_time_le_of_not_feasible`,
  `exists_guardedBranchCertificate_time_le`, `guardedBranchingCertificate_time_eq`,
  `guardedBranchingCertificate_space_eq`, `guardedBranchingCertificate_time_le`,
  `polyBounded_guardedBranchingCertificate_space`, `polyBounded_sparsePolyCounterCertificate_space`,
  `sparsePolyCounterCertificate_time_le_of_feasible`,
  `sparsePolyCounterCertificate_time_le_of_not_feasible`,
  `exists_real_exp_bound_countSparsePolySystem`: polynomial workspace, exact certificate step/space
  equations, and fallback-absorbed time bounds.
* `computableInPolyTime_compileContextParityInput`, `contextParityCertificate_time_eq`,
  `contextParityCertificate_time_le`, `polyBounded_contextParityCertificate_space`,
  `countContextParity_eq_numPassing`: §6.3 compilation, runtime decomposition, workspace
  preservation, and `numPassing` exactness.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §5.5 (pp. 38–39) & §6.3.
-/

namespace Cslib.Complexity.SubexponentialSAT.SparsePolyCounter

open Finset Cslib Cslib.BitString Cslib.Complexity Cslib.GenericRAM Cslib.LinearAlgebra
open Turing.MultiTapeTM

public section

/-! ### 1. Native Resource Certificates & Split Time / Polynomial-Space Bounds -/

section ResourceCertificates

variable {branchEval : BranchEvalInput → ℕ}

/-- Selected-branch `NativeCertificate` for `guardedBranchSolver N₀_branch branchEval`. -/
noncomputable def guardedBranchCertificate (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat) :
    NativeCertificate (fun p : ℕ × List (List (List ℕ)) =>
      guardedBranchSolver N₀_branch branchEval p.1 p.2)
      (encProd encUnary encSparseSystem) encNat :=
  ExhaustiveCountFallback.guardedBranchOfPolyTime
    (computableInPolyTime_checkBranchFeasible N₀_branch)
    (cBranch.comp (NativeCertificate.ofPolyTime computableInPolyTime_prepareBranchEvalInput))
    ExhaustiveCountFallback.countSystemExhaustiveCertificate

/-- Exact step-count specification for `guardedBranchCertificate`. -/
theorem guardedBranchCertificate_time_eq (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (p : ℕ × List (List (List ℕ))) :
    (guardedBranchCertificate N₀_branch cBranch).time p =
      (NativeCertificate.ofPolyTime
          (computableInPolyTime_checkBranchFeasible N₀_branch)).time p +
        if checkBranchFeasible N₀_branch p then
          (NativeCertificate.ofPolyTime computableInPolyTime_prepareBranchEvalInput).time p +
            cBranch.time (prepareBranchEvalInput p)
        else ExhaustiveCountFallback.countSystemExhaustiveCertificate.time p := by
  simp only [guardedBranchCertificate, ExhaustiveCountFallback.guardedBranchOfPolyTime,
    NativeCertificate.branch_time, NativeCertificate.comp_time]

/-- Exact workspace specification for `guardedBranchCertificate`. -/
theorem guardedBranchCertificate_space_eq (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (p : ℕ × List (List (List ℕ))) :
    (guardedBranchCertificate N₀_branch cBranch).space p =
      (NativeCertificate.ofPolyTime
          (computableInPolyTime_checkBranchFeasible N₀_branch)).space p +
        if checkBranchFeasible N₀_branch p then
          (NativeCertificate.ofPolyTime computableInPolyTime_prepareBranchEvalInput).space p +
            cBranch.space (prepareBranchEvalInput p)
        else ExhaustiveCountFallback.countSystemExhaustiveCertificate.space p := by
  simp only [guardedBranchCertificate, ExhaustiveCountFallback.guardedBranchOfPolyTime,
    NativeCertificate.branch_space, NativeCertificate.comp_space]

/-- Exhaustive fallback bound on `guardedBranchCertificate.time` when `checkBranchFeasible`
fails. -/
theorem guardedBranchCertificate_time_le_of_not_feasible (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat) :
    ∃ C d : ℕ, ∀ p : ℕ × List (List (List ℕ)),
      checkBranchFeasible N₀_branch p = false →
      (guardedBranchCertificate N₀_branch cBranch).time p ≤
        C * 2 ^ p.1 * ((encProd encUnary encSparseSystem p).length + 1) ^ d := by
  obtain ⟨P_ex, Q_ex, hP, hQ, hT⟩ := ExhaustiveCountFallback.exists_countSystemExhaustive_time_le
  have hok :=
    (NativeCertificate.ofPolyTime_isPolynomial
      (computableInPolyTime_checkBranchFeasible N₀_branch)).1
  obtain ⟨C, d, hCd⟩ := exists_le_mul_two_pow_of_polyBounded (μ := fun p => p.1) hP (hok.add hQ)
    (T := fun p => (NativeCertificate.ofPolyTime
        (computableInPolyTime_checkBranchFeasible N₀_branch)).time p +
      ExhaustiveCountFallback.countSystemExhaustiveCertificate.time p)
    (fun p => by have := hT p; omega)
  refine ⟨C, d, fun p hp => ?_⟩
  simp only [guardedBranchCertificate_time_eq, hp, Bool.false_eq_true, ↓reduceIte]
  exact hCd p

/-- Polynomial workspace preservation for `guardedBranchCertificate`. -/
theorem polyBounded_guardedBranchCertificate_space (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hs : PolyBounded (fun x => (encBranchEvalInput x).length) cBranch.space) :
    PolyBounded (fun p : ℕ × List (List (List ℕ)) => (encProd encUnary encSparseSystem p).length)
      (guardedBranchCertificate N₀_branch cBranch).space :=
  ExhaustiveCountFallback.polyBounded_branch_space
    (NativeCertificate.ofPolyTime (computableInPolyTime_checkBranchFeasible N₀_branch)) _ _
    (NativeCertificate.ofPolyTime_isPolynomial _).2
    ((NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_prepareBranchEvalInput).2.add
      (hs.comp computableInPolyTime_prepareBranchEvalInput.polyBounded_length))
    ExhaustiveCountFallback.polyBounded_countSystemExhaustive_space

/-- Constant-threshold branch-fallback time bound when `checkBranchFeasible = false → p.1 < N₁`. -/
theorem exists_guardedBranchCertificate_time_le (N₀_branch N₁ : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat) :
    ∃ C_br d_br : ℕ, ∀ p : ℕ × List (List (List ℕ)),
      (checkBranchFeasible N₀_branch p = false → p.1 < N₁) →
      (guardedBranchCertificate N₀_branch cBranch).time p ≤
        (if checkBranchFeasible N₀_branch p then cBranch.time (prepareBranchEvalInput p) else 0) +
          C_br * ((encProd encUnary encSparseSystem p).length + 1) ^ d_br := by
  have hok :=
    NativeCertificate.ofPolyTime_isPolynomial (computableInPolyTime_checkBranchFeasible N₀_branch)
  have hp := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_prepareBranchEvalInput
  obtain ⟨P_ex, Q_ex, hP, hQ, ht_ex⟩ := ExhaustiveCountFallback.exists_countSystemExhaustive_time_le
  have hpoly : PolyBounded
      (fun p : ℕ × List (List (List ℕ)) => (encProd encUnary encSparseSystem p).length)
      (fun p => (NativeCertificate.ofPolyTime
          (computableInPolyTime_checkBranchFeasible N₀_branch)).time p +
        (NativeCertificate.ofPolyTime computableInPolyTime_prepareBranchEvalInput).time p +
        ((2 ^ N₁ + 1) * P_ex p + Q_ex p)) := by growth_poly
  obtain ⟨C_br, d_br, hCd⟩ := hpoly.exists_le
  refine ⟨C_br, d_br, fun ⟨n', eqs'⟩ hthresh => ?_⟩
  simp only [guardedBranchCertificate, ExhaustiveCountFallback.guardedBranchOfPolyTime,
    NativeCertificate.branch_time, NativeCertificate.comp_time]
  have hbound := hCd (n', eqs')
  cases h : checkBranchFeasible N₀_branch (n', eqs')
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    have hpow : 2 ^ n' ≤ 2 ^ N₁ := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt (hthresh h))
    have hex := (ht_ex (n', eqs')).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hpow 1)) _)
    omega
  · simp only [↓reduceIte]
    omega

/-- Native certificate for `HeavyBranchFold.countByBranching (guardedBranchSolver ...)`. -/
noncomputable def guardedBranchingCertificate (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n') :
    NativeCertificate (HeavyBranchFold.countByBranching (guardedBranchSolver N₀_branch branchEval))
      HeavyBranchFold.encBranchInput encNat :=
  let csolver := guardedBranchCertificate N₀_branch cBranch
  { time := fun inp =>
      HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput inp).length +
        (2 ^ inp.vars.length + 1) *
          (HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput inp).length +
            HeavyBranchFold.maxReducedCost csolver.time inp)
    space := fun inp => HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput inp).length +
      HeavyBranchFold.maxReducedCost csolver.space inp
    computes := HeavyBranchFold.countByBranching_computableInO csolver
      (HeavyBranchFold.maxReducedCost csolver.time) (HeavyBranchFold.maxReducedCost csolver.space)
      (fun _ _ _ n' sys' _ => guardedBranchSolver_le_two_pow hbound n' sys')
      (fun _ _ hidx _ _ hred => HeavyBranchFold.le_maxReducedCost csolver.time hidx hred)
      (fun _ _ hidx _ _ hred => HeavyBranchFold.le_maxReducedCost csolver.space hidx hred) }

/-- Exact step-count specification for `guardedBranchingCertificate`. -/
theorem guardedBranchingCertificate_time_eq (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (inp : HeavyBranchFold.BranchInput) :
    (guardedBranchingCertificate N₀_branch cBranch hbound).time inp =
      HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput inp).length +
        (2 ^ inp.vars.length + 1) *
          (HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput inp).length +
            HeavyBranchFold.maxReducedCost (guardedBranchCertificate N₀_branch cBranch).time inp) :=
  by rfl

/-- Exact workspace specification for `guardedBranchingCertificate`. -/
theorem guardedBranchingCertificate_space_eq (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (inp : HeavyBranchFold.BranchInput) :
    (guardedBranchingCertificate N₀_branch cBranch hbound).space inp =
      HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput inp).length +
        HeavyBranchFold.maxReducedCost (guardedBranchCertificate N₀_branch cBranch).space inp :=
  by rfl

/-- Reduced-branch upper bound on `guardedBranchingCertificate.time`. -/
theorem guardedBranchingCertificate_time_le (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (inp : HeavyBranchFold.BranchInput) {R_branch : ℕ}
    (hR : ∀ idx < 2 ^ inp.vars.length, ∀ n' sys',
      HeavyBranchFold.prepareBranch inp.numVars inp.vars
          (lowBits inp.vars.length idx) inp.system = .reduced n' sys' →
        (guardedBranchCertificate N₀_branch cBranch).time (n', sys') ≤ R_branch) :
    (guardedBranchingCertificate N₀_branch cBranch hbound).time inp ≤
      HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput inp).length +
        (2 ^ inp.vars.length + 1) *
          (HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput inp).length +
            R_branch) := by
  rw [guardedBranchingCertificate_time_eq]
  have hmax : HeavyBranchFold.maxReducedCost
      (guardedBranchCertificate N₀_branch cBranch).time inp ≤ R_branch := by
    cases inp with
    | mk n S eqs => exact HeavyBranchFold.maxReducedCost_le hR
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left hmax _)) _

private theorem polyBounded_maxReducedCost_space (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hs : PolyBounded (fun x => (encBranchEvalInput x).length) cBranch.space) :
    PolyBounded (fun b : HeavyBranchFold.BranchInput => (HeavyBranchFold.encBranchInput b).length)
      (HeavyBranchFold.maxReducedCost (guardedBranchCertificate N₀_branch cBranch).space) := by
  obtain ⟨cs, ds, hcs⟩ :=
    (polyBounded_guardedBranchCertificate_space N₀_branch cBranch hs).exists_le
  refine (NativeCertificate.polyBounded_pow_of_polyBounded PolyBounded.self cs ds).mono fun b => ?_
  refine HeavyBranchFold.maxReducedCost_le fun _ _ n' sys' hred => (hcs (n', sys')).trans ?_
  exact Nat.mul_le_mul_left cs
    (Nat.pow_le_pow_left (Nat.add_le_add_right (HeavyBranchFold.length_enc_reduced_le hred) 1) ds)

/-- Independent polynomial workspace preservation for `guardedBranchingCertificate`. -/
theorem polyBounded_guardedBranchingCertificate_space (N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (hs : PolyBounded (fun x => (encBranchEvalInput x).length) cBranch.space) :
    PolyBounded (fun inp => (HeavyBranchFold.encBranchInput inp).length)
      (guardedBranchingCertificate N₀_branch cBranch hbound).space :=
  HeavyBranchFold.polyBounded_branchWorkspace
    (polyBounded_maxReducedCost_space N₀_branch cBranch hs)

/-- Projection `(numVars, equations)` is polynomial-time on `SparseSystemInput`. -/
theorem computableInPolyTime_exhaustProj :
    ComputableInPolyTime (fun inp : SparseSystemInput => (inp.numVars, inp.equations))
      encSparseSystemInput (encProd encUnary encSparseSystem) := by
  fun_prop

/-- **Full native certificate for `countSparsePolySystem N₀_top N₀_branch branchEval`** (§5.5). -/
noncomputable def sparsePolyCounterCertificate (N₀_top N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n') :
    NativeCertificate (countSparsePolySystem N₀_top N₀_branch branchEval)
      encSparseSystemInput encNat :=
  ExhaustiveCountFallback.guardedBranchOfPolyTime (computableInPolyTime_checkTopFeasible N₀_top)
    ((guardedBranchingCertificate N₀_branch cBranch hbound).comp
      (NativeCertificate.ofPolyTime computableInPolyTime_toBranchInput))
    (ExhaustiveCountFallback.countSystemExhaustiveCertificate.comp
      (NativeCertificate.ofPolyTime computableInPolyTime_exhaustProj))

/-- Exact step-count specification for `sparsePolyCounterCertificate`. -/
theorem sparsePolyCounterCertificate_time_eq (N₀_top N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (inp : SparseSystemInput) :
    (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).time inp =
      (NativeCertificate.ofPolyTime (computableInPolyTime_checkTopFeasible N₀_top)).time inp +
        if checkTopFeasible N₀_top inp then
          (NativeCertificate.ofPolyTime computableInPolyTime_toBranchInput).time inp +
            (guardedBranchingCertificate N₀_branch cBranch hbound).time (toBranchInput inp)
        else
          (NativeCertificate.ofPolyTime computableInPolyTime_exhaustProj).time inp +
            ExhaustiveCountFallback.countSystemExhaustiveCertificate.time
              (inp.numVars, inp.equations) := by
  simp only [sparsePolyCounterCertificate, ExhaustiveCountFallback.guardedBranchOfPolyTime,
    NativeCertificate.branch_time, NativeCertificate.comp_time]

/-- Exact workspace specification for `sparsePolyCounterCertificate`. -/
theorem sparsePolyCounterCertificate_space_eq (N₀_top N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (inp : SparseSystemInput) :
    (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).space inp =
      (NativeCertificate.ofPolyTime (computableInPolyTime_checkTopFeasible N₀_top)).space inp +
        if checkTopFeasible N₀_top inp then
          (NativeCertificate.ofPolyTime computableInPolyTime_toBranchInput).space inp +
            (guardedBranchingCertificate N₀_branch cBranch hbound).space (toBranchInput inp)
        else
          (NativeCertificate.ofPolyTime computableInPolyTime_exhaustProj).space inp +
            ExhaustiveCountFallback.countSystemExhaustiveCertificate.space
              (inp.numVars, inp.equations) := by
  simp only [sparsePolyCounterCertificate, ExhaustiveCountFallback.guardedBranchOfPolyTime,
    NativeCertificate.branch_space, NativeCertificate.comp_space]

/-- **Independent polynomial workspace (§5.5, p. 39)** for `sparsePolyCounterCertificate`. -/
theorem polyBounded_sparsePolyCounterCertificate_space (N₀_top N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (hs : PolyBounded (fun x => (encBranchEvalInput x).length) cBranch.space) :
    PolyBounded (fun inp => (encSparseSystemInput inp).length)
      (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).space := by
  have hs_br := polyBounded_guardedBranchingCertificate_space N₀_branch cBranch hbound hs
  have hto := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_toBranchInput
  have hpr := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_exhaustProj
  exact ExhaustiveCountFallback.polyBounded_branch_space
    (NativeCertificate.ofPolyTime (computableInPolyTime_checkTopFeasible N₀_top))
    ((guardedBranchingCertificate N₀_branch cBranch hbound).comp
      (NativeCertificate.ofPolyTime computableInPolyTime_toBranchInput))
    _ (NativeCertificate.ofPolyTime_isPolynomial _).2
    (hto.2.add (hs_br.comp computableInPolyTime_toBranchInput.polyBounded_length))
    (hpr.2.add (ExhaustiveCountFallback.polyBounded_countSystemExhaustive_space.comp
      computableInPolyTime_exhaustProj.polyBounded_length))

/-- **Feasible-regime multi-branch time bound (§5.5)**: `≤ (2 ^ |S| + 1) * (poly + R)`. -/
theorem sparsePolyCounterCertificate_time_le_of_feasible (N₀_top N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n') :
    ∃ C_ov d_ov : ℕ, ∀ (inp : SparseSystemInput) (R_branch : ℕ),
      let S := HeavyBranchFold.heavyVarList inp.numVars inp.params.heavyThreshold inp.equations
      checkTopFeasible N₀_top inp = true →
      (∀ idx < 2 ^ S.length,
        ∀ n' sys', HeavyBranchFold.prepareBranch inp.numVars S (lowBits S.length idx)
          inp.equations = .reduced n' sys' →
          (guardedBranchCertificate N₀_branch cBranch).time (n', sys') ≤ R_branch) →
      (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).time inp ≤
        (2 ^ S.length + 1) *
          (C_ov * ((encSparseSystemInput inp).length + 1) ^ d_ov + R_branch) := by
  have hok :=
    NativeCertificate.ofPolyTime_isPolynomial (computableInPolyTime_checkTopFeasible N₀_top)
  have hto := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_toBranchInput
  have hstep : PolyBounded (fun inp => (encSparseSystemInput inp).length)
      (fun inp => HeavyBranchFold.stepOverhead
        (HeavyBranchFold.encBranchInput (toBranchInput inp)).length) := by growth_poly
  obtain ⟨C_ov, d_ov, hCov⟩ := ((hok.1.add hto.1).add (hstep.add hstep)).exists_le
  refine ⟨C_ov, d_ov, fun inp R_branch htop hR => ?_⟩
  have hmax : HeavyBranchFold.maxReducedCost (guardedBranchCertificate N₀_branch cBranch).time
      (toBranchInput inp) ≤ R_branch := HeavyBranchFold.maxReducedCost_le hR
  simp only [sparsePolyCounterCertificate, ExhaustiveCountFallback.guardedBranchOfPolyTime,
    NativeCertificate.branch_time, NativeCertificate.comp_time,
    guardedBranchingCertificate_time_eq, htop, ↓reduceIte]
  set S_len :=
    (HeavyBranchFold.heavyVarList inp.numVars inp.params.heavyThreshold inp.equations).length
  set T_ok := (NativeCertificate.ofPolyTime (computableInPolyTime_checkTopFeasible N₀_top)).time inp
  set T_to := (NativeCertificate.ofPolyTime computableInPolyTime_toBranchInput).time inp
  set T_st :=
    HeavyBranchFold.stepOverhead (HeavyBranchFold.encBranchInput (toBranchInput inp)).length
  set P := C_ov * ((encSparseSystemInput inp).length + 1) ^ d_ov
  have hbase : T_ok + T_to + (T_st + T_st) ≤ P := hCov inp
  have hmul := Nat.mul_le_mul_left (2 ^ S_len + 1) (Nat.add_le_add_left hmax T_st)
  calc T_ok + (T_to + (T_st + (2 ^ S_len + 1) * (T_st + HeavyBranchFold.maxReducedCost
          (guardedBranchCertificate N₀_branch cBranch).time (toBranchInput inp))))
      ≤ (T_ok + T_to + T_st) + (2 ^ S_len + 1) * (T_st + R_branch) := by omega
    _ ≤ (2 ^ S_len + 1) * (T_ok + T_to + T_st) + (2 ^ S_len + 1) * (T_st + R_branch) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
    _ = (2 ^ S_len + 1) * (T_ok + T_to + (T_st + T_st) + R_branch) := by ring
    _ ≤ (2 ^ S_len + 1) * (P + R_branch) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hbase _)

/-- **Fallback-regime time bound (§5.5)**: when `checkTopFeasible` fails,
`sparsePolyCounterCertificate` runs in `C * 2 ^ inp.numVars * (|inp| + 1) ^ d` steps. -/
theorem sparsePolyCounterCertificate_time_le_of_not_feasible (N₀_top N₀_branch : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n') :
    ∃ C d : ℕ, ∀ inp : SparseSystemInput,
      checkTopFeasible N₀_top inp = false →
      (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).time inp ≤
        C * 2 ^ inp.numVars * ((encSparseSystemInput inp).length + 1) ^ d := by
  obtain ⟨P_ex, Q_ex, hP0, hQ0, hT⟩ :=
    ExhaustiveCountFallback.exists_countSystemExhaustive_time_le
  have hok :=
    (NativeCertificate.ofPolyTime_isPolynomial (computableInPolyTime_checkTopFeasible N₀_top)).1
  have hpr := (NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_exhaustProj).1
  obtain ⟨C, d, hCd⟩ := exists_le_mul_two_pow_of_polyBounded
    (μ := fun inp : SparseSystemInput => inp.numVars)
    (hP0.comp computableInPolyTime_exhaustProj.polyBounded_length)
    ((hok.add hpr).add (hQ0.comp computableInPolyTime_exhaustProj.polyBounded_length))
    (T := fun inp => (NativeCertificate.ofPolyTime
        (computableInPolyTime_checkTopFeasible N₀_top)).time inp +
      ((NativeCertificate.ofPolyTime computableInPolyTime_exhaustProj).time inp +
        ExhaustiveCountFallback.countSystemExhaustiveCertificate.time
          (inp.numVars, inp.equations)))
    (fun inp => by have := hT (inp.numVars, inp.equations); dsimp only at this ⊢; omega)
  refine ⟨C, d, fun inp hfalse => ?_⟩
  simp only [sparsePolyCounterCertificate_time_eq, hfalse, Bool.false_eq_true, ↓reduceIte]
  exact hCd inp

/-- **Subexponential real-exponent constant absorption across families (§5.5, p. 39)**: absorbs
bounded-`n` fallback regimes into `O((|encI x| + 1) ^ e * ⌈(2 : ℝ) ^ E x⌉₊)` time and poly space. -/
theorem exists_real_exp_bound_countSparsePolySystem {ι : Type} {encI : ι ↪ List Bool}
    {mk : ι → SparseSystemInput} (N₀_top N₀_branch N_lim : ℕ)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (hs : PolyBounded (fun y => (encBranchEvalInput y).length) cBranch.space)
    (hmk : ComputableInPolyTime mk encI encSparseSystemInput)
    {E : ι → ℝ} {C_f d_f : ℕ} (hE : ∀ x, 0 ≤ E x)
    (hthresh : ∀ x, checkTopFeasible N₀_top (mk x) = false → (mk x).numVars < N_lim)
    (ht_fast : ∀ x, checkTopFeasible N₀_top (mk x) = true →
      (((guardedBranchingCertificate N₀_branch cBranch hbound).comp
        (NativeCertificate.ofPolyTime computableInPolyTime_toBranchInput)).time (mk x) : ℝ) ≤
        (C_f : ℝ) * ((encI x).length + 1 : ℝ) ^ d_f * (2 : ℝ) ^ E x) :
    ∃ e : ℕ, ∃ S : ι → ℕ, PolyBounded (fun x => (encI x).length) S ∧
      ComputableInOWithOutput (fun x => countSparsePolySystem N₀_top N₀_branch branchEval (mk x))
        encI encNat (fun x => ((encI x).length + 1) ^ e * ⌈(2 : ℝ) ^ E x⌉₊) S := by
  let cMk := NativeCertificate.ofPolyTime hmk
  have hcMk := NativeCertificate.ofPolyTime_isPolynomial hmk
  let cFast0 := (guardedBranchingCertificate N₀_branch cBranch hbound).comp
    (NativeCertificate.ofPolyTime computableInPolyTime_toBranchInput)
  let cFast := cFast0.comp cMk
  let cEx := (ExhaustiveCountFallback.countSystemExhaustiveCertificate.comp
    (NativeCertificate.ofPolyTime computableInPolyTime_exhaustProj)).comp cMk
  have hok := (computableInPolyTime_checkTopFeasible N₀_top).comp hmk
  have hto := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_toBranchInput
  have hs_fast : PolyBounded (fun x => (encI x).length) cFast.space :=
    hcMk.2.add ((hto.2.add
      ((polyBounded_guardedBranchingCertificate_space N₀_branch cBranch hbound hs).comp
        computableInPolyTime_toBranchInput.polyBounded_length)).comp hmk.polyBounded_length)
  have hpr := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_exhaustProj
  have hs_ex : PolyBounded (fun x => (encI x).length) cEx.space :=
    hcMk.2.add ((hpr.2.add (ExhaustiveCountFallback.polyBounded_countSystemExhaustive_space.comp
      computableInPolyTime_exhaustProj.polyBounded_length)).comp hmk.polyBounded_length)
  obtain ⟨P_ex, Q_ex, hP0, hQ0, ht_ex0⟩ :=
    ExhaustiveCountFallback.exists_countSystemExhaustive_time_le
  have hproj_len := computableInPolyTime_exhaustProj.polyBounded_length.comp hmk.polyBounded_length
  have hQ : PolyBounded (fun x => (encI x).length)
      (fun x => cMk.time x + (NativeCertificate.ofPolyTime computableInPolyTime_exhaustProj).time
        (mk x) + Q_ex ((mk x).numVars, (mk x).equations)) := by growth_poly
  obtain ⟨cm, dm, hcm⟩ := hcMk.1.exists_le
  have ht_fast' (x : ι) (hx : checkTopFeasible N₀_top (mk x) = true) :
      (cFast.time x : ℝ) ≤
        ((C_f + cm : ℕ) : ℝ) * ((encI x).length + 1 : ℝ) ^ (d_f + dm) * (2 : ℝ) ^ E x := by
    have hm1 : (cMk.time x : ℝ) ≤ (cm : ℝ) * ((encI x).length + 1 : ℝ) ^ (d_f + dm) := by
      exact_mod_cast (hcm x).trans (Nat.mul_le_mul_left cm
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left dm d_f)))
    have hp2 : ((encI x).length + 1 : ℝ) ^ d_f ≤ ((encI x).length + 1 : ℝ) ^ (d_f + dm) := by
      exact_mod_cast Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right d_f dm)
    have htwo : (1 : ℝ) ≤ (2 : ℝ) ^ E x := Real.one_le_rpow (by norm_num) (hE x)
    have hm_exp : (cMk.time x : ℝ) ≤
        (cm : ℝ) * ((encI x).length + 1 : ℝ) ^ (d_f + dm) * (2 : ℝ) ^ E x :=
      (hm1.trans_eq (mul_one _).symm).trans (mul_le_mul_of_nonneg_left htwo (by positivity))
    have hf_exp := (ht_fast x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp2 (Nat.cast_nonneg C_f)) (by positivity))
    have htime : cFast.time x = cMk.time x + cFast0.time (mk x) := rfl
    rw [htime]
    push_cast
    linarith
  obtain ⟨_, e, S, hS, _, hcomp⟩ :=
    ExhaustiveCountFallback.exists_real_exp_bound_of_guarded_fallback hok cFast cEx
      (f := fun x => countSparsePolySystem N₀_top N₀_branch branchEval (mk x))
      (fun x hx => (ite_eq_left hx).symm)
      (fun x hx => (ite_eq_right (Bool.eq_false_iff.mp hx)).symm)
      hs_fast hs_ex hthresh (hP0.comp hproj_len) hQ hE ht_fast'
      (fun x _ => by
        have ht := ht_ex0 ((mk x).numVars, (mk x).equations)
        dsimp only at ht
        change cMk.time x + ((NativeCertificate.ofPolyTime computableInPolyTime_exhaustProj).time
          (mk x) + ExhaustiveCountFallback.countSystemExhaustiveCertificate.time
            ((mk x).numVars, (mk x).equations)) ≤ _
        omega)
  exact ⟨e, S, hS, hcomp⟩

end ResourceCertificates

/-! ### 2. Context-Carrying §6.3 Parity-System Wrapper (`countContextParity`) -/

section ContextWrapper

open Cslib.Logic.PL.CNF.GreedyContext (encContextRows)

variable {C : Type} {encC : C ↪ List Bool} {nOf sDivOf b₀Of : C → ℕ} {φOf : C → Logic.PL.CNF ℕ}
variable {branchEval : BranchEvalInput → ℕ}

/-- Compile `(ctx, rows)` into `SparseSystemInput` via `compileParitySystemBounded k_deg` (§6.3). -/
@[expose] def compileContextParityInput (k_deg : ℕ) (nOf sDivOf b₀Of : C → ℕ)
    (φOf : C → Logic.PL.CNF ℕ) (p : C × List (List Bool)) : SparseSystemInput :=
  { numVars := nOf p.1
    params := { degreeCap := k_deg, branchDiv := sDivOf p.1, heavyThreshold := b₀Of p.1 }
    equations := compileParitySystemBounded k_deg (φOf p.1) p.2 }

/-- Context-carrying parity-system counter `(ctx, rows) ↦ ℕ` matching `GreedyContext` (§6.3). -/
@[expose] def countContextParity (N₀_top N₀_branch k_deg : ℕ) (nOf sDivOf b₀Of : C → ℕ)
    (φOf : C → Logic.PL.CNF ℕ) (branchEval : BranchEvalInput → ℕ) (p : C × List (List Bool)) : ℕ :=
  countSparsePolySystem N₀_top N₀_branch branchEval
    (compileContextParityInput k_deg nOf sDivOf b₀Of φOf p)

/-- `compileContextParityInput` is computable in polynomial time from poly-time projections. -/
theorem computableInPolyTime_compileContextParityInput (k_deg : ℕ)
    (hn : ComputableInPolyTime nOf encC encUnary) (hs : ComputableInPolyTime sDivOf encC encNat)
    (hb : ComputableInPolyTime b₀Of encC encNat) (hφ : ComputableInPolyTime φOf encC encCNF) :
    ComputableInPolyTime (compileContextParityInput k_deg nOf sDivOf b₀Of φOf)
      (encContextRows encC) encSparseSystemInput := by
  fun_prop [compileContextParityInput]

/-- **Uniform `NativeCertificate` for `countContextParity`** matching `GreedyContext` (§6.3). -/
noncomputable def contextParityCertificate (N₀_top N₀_branch k_deg : ℕ)
    (hn : ComputableInPolyTime nOf encC encUnary) (hs : ComputableInPolyTime sDivOf encC encNat)
    (hb : ComputableInPolyTime b₀Of encC encNat) (hφ : ComputableInPolyTime φOf encC encCNF)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n') :
    NativeCertificate (countContextParity N₀_top N₀_branch k_deg nOf sDivOf b₀Of φOf branchEval)
      (encContextRows encC) encNat :=
  (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).comp
    (NativeCertificate.ofPolyTime
      (computableInPolyTime_compileContextParityInput k_deg hn hs hb hφ))

/-- Exact step-count specification for `contextParityCertificate`. -/
theorem contextParityCertificate_time_eq (N₀_top N₀_branch k_deg : ℕ)
    (hn : ComputableInPolyTime nOf encC encUnary) (hs : ComputableInPolyTime sDivOf encC encNat)
    (hb : ComputableInPolyTime b₀Of encC encNat) (hφ : ComputableInPolyTime φOf encC encCNF)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (p : C × List (List Bool)) :
    (contextParityCertificate N₀_top N₀_branch k_deg hn hs hb hφ cBranch hbound).time p =
      (NativeCertificate.ofPolyTime
          (computableInPolyTime_compileContextParityInput k_deg hn hs hb hφ)).time p +
        (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).time
          (compileContextParityInput k_deg nOf sDivOf b₀Of φOf p) :=
  by rfl

/-- Exact workspace specification for `contextParityCertificate` (§6.3). -/
theorem contextParityCertificate_space_eq (N₀_top N₀_branch k_deg : ℕ)
    (hn : ComputableInPolyTime nOf encC encUnary) (hs : ComputableInPolyTime sDivOf encC encNat)
    (hb : ComputableInPolyTime b₀Of encC encNat) (hφ : ComputableInPolyTime φOf encC encCNF)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (p : C × List (List Bool)) :
    (contextParityCertificate N₀_top N₀_branch k_deg hn hs hb hφ cBranch hbound).space p =
      (NativeCertificate.ofPolyTime
          (computableInPolyTime_compileContextParityInput k_deg hn hs hb hφ)).space p +
        (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).space
          (compileContextParityInput k_deg nOf sDivOf b₀Of φOf p) :=
  by rfl

/-- Polynomial-compilation overhead bound on `contextParityCertificate.time` (§6.3). -/
theorem contextParityCertificate_time_le (N₀_top N₀_branch k_deg : ℕ)
    (hn : ComputableInPolyTime nOf encC encUnary) (hs : ComputableInPolyTime sDivOf encC encNat)
    (hb : ComputableInPolyTime b₀Of encC encNat) (hφ : ComputableInPolyTime φOf encC encCNF)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n') :
    ∃ C_ov d_ov : ℕ, ∀ p : C × List (List Bool),
      (contextParityCertificate N₀_top N₀_branch k_deg hn hs hb hφ cBranch hbound).time p ≤
        (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).time
            (compileContextParityInput k_deg nOf sDivOf b₀Of φOf p) +
          C_ov * ((encContextRows encC p).length + 1) ^ d_ov := by
  obtain ⟨C_ov, d_ov, hCd⟩ :=
    (NativeCertificate.ofPolyTime_isPolynomial
      (computableInPolyTime_compileContextParityInput k_deg hn hs hb hφ)).1.exists_le
  exact ⟨C_ov, d_ov, fun p => by
    rw [contextParityCertificate_time_eq]
    have h := hCd p
    omega⟩

/-- Polynomial workspace preservation for `contextParityCertificate` (§6.3). -/
theorem polyBounded_contextParityCertificate_space (N₀_top N₀_branch k_deg : ℕ)
    (hn : ComputableInPolyTime nOf encC encUnary) (hs : ComputableInPolyTime sDivOf encC encNat)
    (hb : ComputableInPolyTime b₀Of encC encNat) (hφ : ComputableInPolyTime φOf encC encCNF)
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (hs_br : PolyBounded (fun x => (encBranchEvalInput x).length) cBranch.space) :
    PolyBounded (fun p => (encContextRows encC p).length)
      (contextParityCertificate N₀_top N₀_branch k_deg hn hs hb hφ cBranch hbound).space := by
  have hcomp := computableInPolyTime_compileContextParityInput k_deg hn hs hb hφ
  exact (NativeCertificate.ofPolyTime_isPolynomial hcomp).2.add
    ((polyBounded_sparsePolyCounterCertificate_space N₀_top N₀_branch cBranch hbound hs_br).comp
      hcomp.polyBounded_length)

/-- **Exact agreement with `numPassing` (§6.3, Lemma 6.2)** on `Fin (nOf ctx)`. -/
theorem countContextParity_eq_numPassing {N₀_top N₀_branch k_deg : ℕ}
    (hbranch : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) = HeavyBranchFold.rootCount n' eqs')
    (ctx : C) (φFin : Logic.PL.CNF (Fin (nOf ctx))) (rows : List (List Bool))
    (hφ_eq : φOf ctx = φFin.map (List.map fun l => ((l.1 : ℕ), l.2)))
    (hk : ∀ c ∈ φFin, c.length ≤ k_deg) :
    countContextParity N₀_top N₀_branch k_deg nOf sDivOf b₀Of φOf branchEval (ctx, rows) =
      numPassing φFin.violations (rows.map (ofList φFin.length)) := by
  have hk_nat : ∀ c ∈ φOf ctx, c.length ≤ k_deg := hφ_eq ▸ fun _ hc =>
    let ⟨c₀, hc₀, h⟩ := List.mem_map.mp hc
    h ▸ (List.length_map _).trans_le (hk c₀ hc₀)
  have hlen : (φOf ctx).length = φFin.length := hφ_eq ▸ List.length_map _
  rw [countContextParity, countSparsePolySystem_eq_rootCount hbranch]
  dsimp only [compileContextParityInput]
  rw [compileParitySystemBounded_eq_compileParitySystem hk_nat, HeavyBranchFold.rootCount,
    numPassing]
  congr 1
  ext σ
  simp only [mem_filter, mem_univ, true_and, evalSystem_compileParitySystem_iff_passesTests,
    PassesTests, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have hdot (r : List Bool) :
      ofList (φOf ctx).length r ⬝ᵥ (φOf ctx).violations (HeavyBranchFold.extendAssignment σ) =
        ofList φFin.length r ⬝ᵥ φFin.violations σ := by
    unfold dotProduct
    rw [← (finCongr hlen.symm).sum_comp]
    refine sum_congr rfl fun e _ => ?_
    simp only [finCongr_apply, ofList, Fin.val_cast, Logic.PL.CNF.violations, List.get_eq_getElem,
      hφ_eq, List.getElem_map, Logic.PL.Clause.eval, List.any_map]
    congr 2
    exact List.any_congr rfl fun l => by
      simp only [Function.comp_apply, Logic.PL.Literal.eval, HeavyBranchFold.extendAssignment_coe]
  exact forall_congr' fun r => imp_congr_right fun _ => (congrArg (· = false) (hdot r)).to_iff

end ContextWrapper

end

end Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
