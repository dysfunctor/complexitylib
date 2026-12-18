/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import CslibFrontier.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery
import CslibFrontier.Init
import CslibFrontier.Foundations.Analysis.CompressedSensing.WelchAndDeVoreCoherence
import Mathlib.Data.Nat.Prime.Basic

/-!
# Compressed sensing tests

Consolidated tests for null-space properties, sharp RIP and iterative recovery,
and Welch/DeVore coherence bounds.
-/

assert_not_exists Complex

set_option linter.privateModule false

/-! ## Tests for `CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence` -/
namespace CslibFrontierTests.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence

open Finset Cslib.CompressedSensing
open scoped BigOperators ENNReal

/-! ### 1. Sparsity, best `s`-term error, Stechkin tail, and shell-partition witnesses -/

/-- Concrete `2`-sparse vector in `ℝ⁴` exercising `isSparse_iff_card_supportSet_le` and
`bestSparseErrL1_eq_zero_iff`. -/
theorem witness_sparse_support_and_zero_err :
    let x : Fin 4 → ℝ := ![3, 0, -2, 0]
    IsSparse 2 x ∧ (supportSet x).card ≤ 2 ∧ bestSparseErrL1 2 x = 0 := by
  dsimp only
  let x : Fin 4 → ℝ := ![3, 0, -2, 0]
  have hx : IsSparse 2 x := by
    refine ⟨{0, 2}, by decide, fun j hj => ?_⟩
    fin_cases j
    · exact absurd (by decide : (0 : Fin 4) ∈ ({0, 2} : Finset (Fin 4))) hj
    · rfl
    · exact absurd (by decide : (2 : Fin 4) ∈ ({0, 2} : Finset (Fin 4))) hj
    · rfl
  exact ⟨hx, (isSparse_iff_card_supportSet_le x).mp hx, (bestSparseErrL1_eq_zero_iff x).mpr hx⟩

/-- Concrete non-sparse vector `![4, -2, 1]` exercising `bestSparseErrL1_le_l1Norm_sub` and
`topSupport_spec`. -/
theorem witness_bestSparseErrL1_and_topSupport :
    let x : Fin 3 → ℝ := ![4, -2, 1]
    let z : Fin 3 → ℝ := ![4, 0, 0]
    bestSparseErrL1 1 x ≤ l1Norm (x - z) ∧
      (topSupport 1 x).card = 1 ∧
      bestSparseErrL1 1 x = l1Norm (restrictSupport (topSupport 1 x)ᶜ x) := by
  dsimp only
  let x : Fin 3 → ℝ := ![4, -2, 1]
  let z : Fin 3 → ℝ := ![4, 0, 0]
  have hz : IsSparse 1 z := by
    refine ⟨{0}, by decide, fun j hj => ?_⟩
    fin_cases j
    · exact absurd (by decide : (0 : Fin 3) ∈ ({0} : Finset (Fin 3))) hj
    · rfl
    · rfl
  obtain ⟨hTcard, _, hTerr, _⟩ := topSupport_spec 1 x
  exact ⟨bestSparseErrL1_le_l1Norm_sub x z hz, hTcard, hTerr⟩

/-- Concrete `N = 3, s = 2` witness `![1, 1, 1]` exercising `l2Norm_compl_topSupport_le` and
`exists_shell_partition_l2_sum_le`. -/
theorem witness_stechkin_and_shell_partition_boundary :
    let v : Fin 3 → ℝ := ![1, 1, 1]
    l2Norm (restrictSupport (topSupport 2 v)ᶜ v) ≤ l1Norm v / (2 * Real.sqrt 2) ∧
      ∃ (K : ℕ) (hK : 1 ≤ K) (S : Fin K → Finset (Fin 3)),
        (∀ k, (S k).card ≤ 2) ∧
        (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂)) ∧
        Finset.univ.biUnion S = Finset.univ ∧
        S ⟨0, hK⟩ = topSupport 2 v ∧
        (∑ k : Fin K, if k.val = 0 then (0 : ℝ) else l2Norm (restrictSupport (S k) v)) ≤
          l1Norm v / Real.sqrt 2 ∧
        (∑ k : Fin K, if k.val ≤ 1 then (0 : ℝ) else l2Norm (restrictSupport (S k) v)) ≤
          l1Norm (restrictSupport (topSupport 2 v)ᶜ v) / Real.sqrt 2 := by
  dsimp only
  let v : Fin 3 → ℝ := ![1, 1, 1]
  have hst := l2Norm_compl_topSupport_le (s := 2) (by decide) v
  have hsh := exists_shell_partition_l2_sum_le (s := 2) (by decide) v
  simpa only [Nat.cast_ofNat] using And.intro hst hsh

/-! ### 2. Null-Space Property and Robust NSP recovery witnesses -/

private lemma identity_hasRobustNSP (N s : ℕ) :
    HasRobustNSP (1 : Matrix (Fin N) (Fin N) ℝ) s 0 1 := by
  refine ⟨le_rfl, zero_lt_one, zero_le_one, fun v S _ => ?_⟩
  simp only [zero_div, zero_mul, zero_add, one_mul, Matrix.one_mulVec, l2Norm]
  refine Real.sqrt_le_sqrt ?_
  simp only [l2NormSq, restrictSupport]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact le_rfl
  · simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (v j)

/-- Concrete identity-matrix witness exercising `HasRobustNSP.toL1RobustNSP`,
`HasL1RobustNSP.toNullSpaceProperty`, `hasNullSpaceProperty_iff_basisPursuit_unique`,
`HasL1RobustNSP.noisy_recovery_l1`, `HasRobustNSP.noisy_recovery_l1`, and
`HasRobustNSP.noisy_recovery_l2` on noisy `ε = 1` measurements `y = ![2, 0, 0]` of
`x = ![2, 1, 0]` with noisy Basis Pursuit minimizer `xHat = ![1, 0, 0]`. -/
theorem witness_robustNSP_and_noisy_recovery :
    let I : Matrix (Fin 3) (Fin 3) ℝ := 1
    let x : Fin 3 → ℝ := ![2, 1, 0]
    let xHat : Fin 3 → ℝ := ![1, 0, 0]
    HasNullSpaceProperty I 1 ∧
      HasL1RobustNSP I 1 0 (1 * Real.sqrt 1) ∧
      (IsBasisPursuitSol I (I.mulVec ![5, 0, 0]) ![5, 0, 0] ∧
        ∀ z, IsBasisPursuitSol I (I.mulVec ![5, 0, 0]) z → z = ![5, 0, 0]) ∧
      l1Norm (xHat - x) ≤
        2 * (1 + 0) / (1 - 0) * bestSparseErrL1 1 x +
          4 * (1 * Real.sqrt 1) / (1 - 0) * 1 ∧
      l1Norm (xHat - x) ≤
        2 * (1 + 0) / (1 - 0) * bestSparseErrL1 1 x +
          4 * 1 * Real.sqrt 1 / (1 - 0) * 1 ∧
      l2Norm (xHat - x) ≤
        (1 + 2 * 0) * (1 + 0) / ((1 - 0) * Real.sqrt 1) * bestSparseErrL1 1 x +
          2 * (2 + 0) / (1 - 0) * 1 * 1 := by
  dsimp only
  let I : Matrix (Fin 3) (Fin 3) ℝ := 1
  let x : Fin 3 → ℝ := ![2, 1, 0]
  let y : Fin 3 → ℝ := ![2, 0, 0]
  let xHat : Fin 3 → ℝ := ![1, 0, 0]
  have hrob : HasRobustNSP I 1 0 1 := identity_hasRobustNSP 3 1
  have hl1nsp : HasL1RobustNSP I 1 0 (1 * Real.sqrt 1) := by
    simpa only [Nat.cast_one] using hrob.toL1RobustNSP
  have hnsp : HasNullSpaceProperty I 1 := hl1nsp.toNullSpaceProperty
  have hsp : IsSparse 1 (![5, 0, 0] : Fin 3 → ℝ) := by
    refine ⟨{0}, by decide, fun j hj => ?_⟩
    fin_cases j
    · exact absurd (by decide : (0 : Fin 3) ∈ ({0} : Finset (Fin 3))) hj
    · rfl
    · rfl
  have hbp := (hasNullSpaceProperty_iff_basisPursuit_unique I).mp hnsp ![5, 0, 0] hsp
  have hx1 : l2Norm (I.mulVec x - y) ≤ 1 := by
    simp only [I, Matrix.one_mulVec, l2Norm, l2NormSq, Fin.sum_univ_three, Pi.sub_apply,
      x, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hxh1 : l2Norm (I.mulVec xHat - y) ≤ 1 := by
    simp only [I, Matrix.one_mulVec, l2Norm, l2NormSq, Fin.sum_univ_three, Pi.sub_apply,
      xHat, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hsol : IsNoisyBasisPursuitSol I y 1 xHat := by
    refine ⟨hxh1, fun z hz => ?_⟩
    have hzsq : l2NormSq (z - y) ≤ 1 := by
      simp only [l2Norm, I, Matrix.one_mulVec] at hz
      linarith [(Real.sqrt_le_iff.mp hz).2]
    simp only [l2NormSq, Fin.sum_univ_three, Pi.sub_apply, y, Matrix.cons_val_zero] at hzsq
    have h0sq : (z 0 - 2) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (z 1 - (![2, 0, 0] : Fin 3 → ℝ) 1),
        sq_nonneg (z 2 - (![2, 0, 0] : Fin 3 → ℝ) 2)]
    have hz0 : 1 ≤ |z 0| := by
      have : 1 ≤ z 0 := by nlinarith
      exact this.trans (le_abs_self _)
    simp only [l1Norm, Fin.sum_univ_three, xHat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, abs_one, abs_zero, add_zero]
    linarith [abs_nonneg (z 1), abs_nonneg (z 2)]
  exact ⟨hnsp, hl1nsp, hbp, hl1nsp.noisy_recovery_l1 hx1 hsol,
    by simpa only [Nat.cast_one] using hrob.noisy_recovery_l1 hx1 hsol,
    by simpa only [Nat.cast_one] using hrob.noisy_recovery_l2 (by decide : 1 ≤ 1) hx1 hsol⟩

/-! ### 3. Mutual coherence, Gershgorin RIP, BP / OMP recovery, and simplex sharpness witnesses -/

/-- Concrete `3 × 4` regular-tetrahedron simplex ETF (`s = 2`, `μ = 1/3`): exact Basis Pursuit,
OMP recovery, and Gershgorin RIP at `s = 1` and `s = 2`, paired with sharp failure of both BP and
OMP at `s = 2` (`2 * 2 = 1 + μ⁻¹`). -/
theorem witness_simplex_etf_recovery_vs_sharp_failure :
    let A := simplexSensingMatrix 2
    let x1 : Fin 4 → ℝ := ![2, 0, 0, 0]
    mutualCoherence A ≤ 1 ∧
      mutualCoherence A = (1 : ℝ≥0∞) / 3 ∧
      HasRIP A 1 0 ∧
      HasRIP A 2 (1 / 3) ∧
      (∀ xHat, IsBasisPursuitSol A (A.mulVec x1) xHat → xHat = x1) ∧
      ompRun A (A.mulVec x1) 1 = x1 ∧
      ((∀ j, j ∉ ({0} : Finset (Fin 4)) → leastSquaresOnSupport A {0} (A.mulVec x1) j = 0) ∧
        ∀ j ∈ ({0} : Finset (Fin 4)),
          ∑ i : Fin 3, A i j * (A.mulVec x1 i -
            A.mulVec (leastSquaresOnSupport A {0} (A.mulVec x1)) i) = 0) ∧
      ¬ HasNullSpaceProperty A 2 := by
  dsimp only
  let A := simplexSensingMatrix 2
  let x1 : Fin 4 → ℝ := ![2, 0, 0, 0]
  obtain ⟨hunit, hμ, _, hnotNSP, _⟩ := simplexSensingMatrix_sharp_failure (s := 2) (by decide)
  have hμ_val : mutualCoherence A = (1 : ℝ≥0∞) / 3 := by
    simpa only [A, show (2 * 2 - 1 : ℕ) = 3 from rfl, Nat.cast_ofNat] using hμ
  have hμ_toReal : (mutualCoherence A).toReal = 1 / 3 := by
    rw [hμ_val, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hrip1 : HasRIP A 1 0 := by
    simpa only [Nat.cast_one, sub_self, zero_mul] using
      hasRIP_of_mutualCoherence (s := 1) hunit (by decide)
  have hrip2 : HasRIP A 2 (1 / 3) := by
    have h := hasRIP_of_mutualCoherence (s := 2) hunit (by decide)
    have hc : (((2 : ℕ) : ℝ) - 1) * (mutualCoherence A).toReal = 1 / 3 := by
      rw [hμ_toReal]; norm_num
    rwa [hc] at h
  have hcond : 2 * ((1 : ℕ) : ℝ≥0∞) * mutualCoherence A < 1 + mutualCoherence A :=
    (two_mul_mutualCoherence_lt_iff hunit.hasNonzeroCols).mpr (by rw [hμ_toReal]; norm_num)
  have hsp1 : IsSparse 1 x1 := by
    refine ⟨{0}, by decide, fun j hj => ?_⟩
    fin_cases j
    · exact absurd (by decide : (0 : Fin 4) ∈ ({0} : Finset (Fin 4))) hj
    · rfl
    · rfl
    · rfl
  have _ := hasL1RobustNSP_of_mutualCoherence (s := 1) hunit hcond
  refine ⟨(mutualCoherence_le_one_iff A).mpr hunit.hasNonzeroCols, hμ_val, hrip1, hrip2,
    fun xHat hsol => basisPursuit_unique_of_mutualCoherence hunit hcond hsp1 hsol,
    ompRun_exact_recovery hunit hcond hsp1,
    leastSquaresOnSupport_spec A {0} (A.mulVec x1),
    hnotNSP⟩

/-- Boundary sharpness witness at `s = 1` (`1 × 2` frame `[1, -1]`, `μ = 1`, `2 = 1 + 1⁻¹`),
together with `s = 0` recovery of the zero vector. -/
theorem witness_simplex_sharp_failure_s1_and_s0_boundary :
    let A := simplexSensingMatrix 1
    HasUnitCols A ∧ mutualCoherence A = 1 ∧ ¬ HasNullSpaceProperty A 1 ∧
      ompRun A (A.mulVec (0 : Fin 2 → ℝ)) 0 = 0 := by
  dsimp only
  obtain ⟨hunit, hμ, _, hnotNSP, _⟩ := simplexSensingMatrix_sharp_failure (s := 1) (by decide)
  have hμ1 : mutualCoherence (simplexSensingMatrix 1) = 1 := by
    simpa only [show (2 * 1 - 1 : ℕ) = 1 from rfl, Nat.cast_one, div_one] using hμ
  have hcond0 : 2 * ((0 : ℕ) : ℝ≥0∞) * mutualCoherence (simplexSensingMatrix 1) <
      1 + mutualCoherence (simplexSensingMatrix 1) := by
    rw [hμ1, Nat.cast_zero, mul_zero, zero_mul]
    norm_num
  have hsp0 : IsSparse 0 (0 : Fin 2 → ℝ) := ⟨∅, le_rfl, fun _ _ => rfl⟩
  exact ⟨hunit, hμ1, hnotNSP, ompRun_exact_recovery hunit hcond0 hsp0⟩

/-- Boundary witnesses separating zero-column matrices (`μ = ⊤ ≠ 0`, `¬ (μ ≤ 1)`, including the
`1 × 1` zero matrix) from an orthonormal dictionary (`μ = 0`), a `1 × 1` nonzero matrix (`μ = 0`),
and a parallel non-unit dictionary (`μ = 1`). -/
theorem witness_mutualCoherence_zero_col_vs_orthonormal :
    let Z : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let Z₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![0]]
    let U₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![3]]
    let I : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 2], ![0, 0]]
    (mutualCoherence Z = ⊤ ∧ mutualCoherence Z ≠ 0 ∧ ¬ (mutualCoherence Z ≤ 1)) ∧
      (mutualCoherence B = ⊤ ∧ mutualCoherence B ≠ 0 ∧ ¬ (mutualCoherence B ≤ 1)) ∧
      (mutualCoherence Z₁ = ⊤ ∧ mutualCoherence Z₁ ≠ 0 ∧ ¬ (mutualCoherence Z₁ ≤ 1)) ∧
      (HasNonzeroCols U₁ ∧ mutualCoherence U₁ = 0 ∧ mutualCoherence U₁ ≤ 1) ∧
      (HasNonzeroCols I ∧ mutualCoherence I = 0 ∧ mutualCoherence I ≤ 1) ∧
      (HasNonzeroCols P ∧ mutualCoherence P = 1 ∧ mutualCoherence P ≤ 1) := by
  dsimp only
  let Z : Matrix (Fin 2) (Fin 2) ℝ := 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let Z₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![0]]
  let U₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![3]]
  let I : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 2], ![0, 0]]
  have hZnot : ¬ HasNonzeroCols Z := fun h => by
    have h0 := h 0
    simp only [Z, Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, lt_self_iff_false] at h0
  have hZtop : mutualCoherence Z = ⊤ := (mutualCoherence_eq_top_iff Z).mpr hZnot
  have hBnot : ¬ HasNonzeroCols B := fun h => by
    have h1 := h 1
    simp only [B, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1
    norm_num at h1
  have hBtop : mutualCoherence B = ⊤ := (mutualCoherence_eq_top_iff B).mpr hBnot
  have hZ₁not : ¬ HasNonzeroCols Z₁ := fun h => by
    have h0 := h 0
    simp only [Z₁, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero] at h0
    norm_num at h0
  have hZ₁top : mutualCoherence Z₁ = ⊤ := (mutualCoherence_eq_top_iff Z₁).mpr hZ₁not
  have hU₁cols : HasNonzeroCols U₁ := fun j => by
    fin_cases j
    simp only [U₁, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
    norm_num
  have hU₁0 : mutualCoherence U₁ = 0 := by
    classical
    simp only [mutualCoherence, hU₁cols, ↓reduceIte]
    have hemp : (Finset.univ : Finset (Fin 1)).offDiag = ∅ := by decide
    rw [hemp, Finset.sup_empty]
    rfl
  have hIcols : HasNonzeroCols I := fun j => by
    fin_cases j <;> simp only [I, Fin.sum_univ_two, Matrix.one_apply] <;> norm_num
  have hI0 : mutualCoherence I = 0 := by
    classical
    simp only [mutualCoherence, hIcols, ↓reduceIte]
    refine le_antisymm (Finset.sup_le fun p hp => ?_) zero_le
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hci : colInner I p.1 p.2 = 0 := by
      rcases p with ⟨j, k⟩
      fin_cases j <;> fin_cases k
      · exact absurd rfl hpne
      · simp only [colInner, I, Fin.sum_univ_two, Matrix.one_apply]; norm_num
      · simp only [colInner, I, Fin.sum_univ_two, Matrix.one_apply]; norm_num
      · exact absurd rfl hpne
    simp only [hci, abs_zero, zero_div, ENNReal.ofReal_zero, le_rfl]
  have hPcols : HasNonzeroCols P := fun j => by
    fin_cases j <;>
      simp only [P, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> norm_num
  have hP1 : mutualCoherence P = 1 := by
    classical
    refine le_antisymm ((mutualCoherence_le_one_iff P).mpr hPcols) ?_
    simp only [mutualCoherence, hPcols, ↓reduceIte]
    have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ (Finset.univ : Finset (Fin 2)).offDiag := by decide
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 =>
      ENNReal.ofReal (|colInner P p.1 p.2| /
        (Real.sqrt (colInner P p.1 p.1) * Real.sqrt (colInner P p.2 p.2)))) hmem
    have hP : ∀ j k : Fin 2, colInner P j k = 4 := fun j k => by
      fin_cases j <;> fin_cases k <;>
        simp only [colInner, P, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
    have hval : |colInner P 0 1| /
        (Real.sqrt (colInner P 0 0) * Real.sqrt (colInner P 1 1)) = 1 := by
      rw [hP 0 1, hP 0 0, hP 1 1, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    rw [hval, ENNReal.ofReal_one] at hle
    exact hle
  exact ⟨⟨hZtop, by rw [hZtop]; exact ENNReal.top_ne_zero,
      fun h => hZnot ((mutualCoherence_le_one_iff Z).mp h)⟩,
    ⟨hBtop, by rw [hBtop]; exact ENNReal.top_ne_zero,
      fun h => hBnot ((mutualCoherence_le_one_iff B).mp h)⟩,
    ⟨hZ₁top, by rw [hZ₁top]; exact ENNReal.top_ne_zero,
      fun h => hZ₁not ((mutualCoherence_le_one_iff Z₁).mp h)⟩,
    ⟨hU₁cols, hU₁0, (mutualCoherence_le_one_iff U₁).mpr hU₁cols⟩,
    ⟨hIcols, hI0, (mutualCoherence_le_one_iff I).mpr hIcols⟩,
    ⟨hPcols, hP1, (mutualCoherence_le_one_iff P).mpr hPcols⟩⟩

end CslibFrontierTests.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence

/-! ## Tests for
`CslibFrontier.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery` -/
namespace CslibFrontierTests.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery

open Finset Cslib.CompressedSensing
open scoped BigOperators ENNReal

private lemma simplex2_hasRIP2 : HasRIP (simplexSensingMatrix 2) 2 (1 / 3) := by
  set A := simplexSensingMatrix 2
  obtain ⟨hunit, hμ, _, _, _⟩ := simplexSensingMatrix_sharp_failure (s := 2) (by decide)
  have hμ_val : (mutualCoherence A).toReal = 1 / 3 := by
    have hμ' : mutualCoherence A = (1 : ℝ≥0∞) / 3 := by
      simpa only [A, show (2 * 2 - 1 : ℕ) = 3 from rfl, Nat.cast_ofNat] using hμ
    rw [hμ', ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have h := hasRIP_of_mutualCoherence (s := 2) hunit (by decide)
  have hc : ((2 : ℕ) - 1 : ℝ) * (mutualCoherence A).toReal = 1 / 3 := by
    rw [hμ_val]
    norm_num
  change HasRIP A 2 (((2 : ℕ) - 1 : ℝ) * (mutualCoherence A).toReal) at h
  rwa [hc] at h

private lemma one_third_lt_inv_sqrt_two : (1 / 3 : ℝ) < 1 / Real.sqrt 2 := by
  have hrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ hrt]
  have hlt : Real.sqrt 2 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-! ### 1. RIP monotonicity, restricted-adjoint bounds, and Cai–Zhang `1 / √2` recovery -/

/-- Concrete `3 × 4` simplex ETF (`δ₂ = 1 / 3`) exercising `HasRIP.mono`,
`HasRIP.restricted_adj_sub_le`, and `HasRIP.restricted_adj_noise_le`. -/
theorem witness_restricted_adjoint_etf :
    let A := simplexSensingMatrix 2
    let x : Fin 4 → ℝ := ![2, 0, 0, 0]
    let e : Fin 3 → ℝ := ![1, 0, 0]
    HasRIP A 1 (1 / 2) ∧
      l2Norm (restrictSupport {0, 1} (x - A.transpose.mulVec (A.mulVec x))) ≤
        (1 / 3) * l2Norm x ∧
      l2Norm (restrictSupport {0, 1} (A.transpose.mulVec e)) ≤
        Real.sqrt (1 + 1 / 3) * l2Norm e := by
  dsimp only
  let A := simplexSensingMatrix 2
  let x : Fin 4 → ℝ := ![2, 0, 0, 0]
  let e : Fin 3 → ℝ := ![1, 0, 0]
  have hrip2 := simplex2_hasRIP2
  have hW : ∃ W : Finset (Fin 4), W.card ≤ 2 ∧ ({0, 1} : Finset (Fin 4)) ⊆ W ∧
      ∀ j : Fin 4, j ∉ W → x j = 0 := by
    refine ⟨{0, 1}, by decide, Finset.Subset.refl _, fun j hj => ?_⟩
    match j with
    | ⟨0, _⟩ => exact absurd (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))) hj
    | ⟨1, _⟩ => exact absurd (by decide : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))) hj
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  exact ⟨hrip2.mono (by decide) (by norm_num),
    hrip2.restricted_adj_sub_le {0, 1} x hW,
    hrip2.restricted_adj_noise_le (by decide) e⟩

/-- Concrete `3 × 4` simplex ETF (`δ₂ = 1 / 3 < 1 / √2`) exercising `cai_zhang_rip_robustNSP`
(at `s = 0` and `s = 1`), `cai_zhang_exact_basisPursuit`, and `cai_zhang_noisy_basisPursuit_l2`. -/
theorem witness_cai_zhang_etf :
    let A := simplexSensingMatrix 2
    let x : Fin 4 → ℝ := ![2, 0, 0, 0]
    HasRobustNSP A 0 (caiZhangRho (1 / 3)) (caiZhangTau (1 / 3)) ∧
      HasRobustNSP A 1 (caiZhangRho (1 / 3)) (caiZhangTau (1 / 3)) ∧
      (∀ xHat, IsBasisPursuitSol A (A.mulVec x) xHat → xHat = x) ∧
      (∀ xHat, IsNoisyBasisPursuitSol A (A.mulVec x) 0 xHat →
        let ρ := caiZhangRho (1 / 3)
        let τ := caiZhangTau (1 / 3)
        l2Norm (xHat - x) ≤
          (1 + 2 * ρ) * (1 + ρ) / ((1 - ρ) * Real.sqrt 1) * bestSparseErrL1 1 x +
            2 * (2 + ρ) / (1 - ρ) * τ * 0 ∧
        l1Norm (xHat - x) ≤
          2 * (1 + ρ) / (1 - ρ) * bestSparseErrL1 1 x +
            4 * τ * Real.sqrt 1 / (1 - ρ) * 0) := by
  dsimp only
  let A := simplexSensingMatrix 2
  let x : Fin 4 → ℝ := ![2, 0, 0, 0]
  have hrip2 := simplex2_hasRIP2
  have hδlt := one_third_lt_inv_sqrt_two
  have hsp1 : IsSparse 1 x := by
    refine ⟨{0}, by decide, fun j hj => ?_⟩
    match j with
    | ⟨0, _⟩ => exact absurd (by decide : (0 : Fin 4) ∈ ({0} : Finset (Fin 4))) hj
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  have hx0 : l2Norm (A.mulVec x - A.mulVec x) ≤ 0 := by
    rw [sub_self, (l2Norm_eq_zero_iff 0).mpr rfl]
  refine ⟨cai_zhang_rip_robustNSP (s := 0) (hrip2.mono (by decide) le_rfl) hδlt,
    cai_zhang_rip_robustNSP (s := 1) hrip2 hδlt,
    fun xHat hsol => cai_zhang_exact_basisPursuit (s := 1) hrip2 hδlt hsp1 hsol,
    fun xHat hsol => ?_⟩
  simpa only [Nat.cast_one] using
    cai_zhang_noisy_basisPursuit_l2 (s := 1) (by decide) hrip2 hδlt hx0 hsol

/-! ### 2. Sparse polytope decomposition witnesses (`k = 2` fractional and `k = 0` boundary) -/

/-- Concrete fractional vector `![1, 1 / 2, -1 / 2, 0] ∈ B₁(2) ∩ B_∞(1)` exercising
`exists_sparse_polytope_convex_comb`. -/
theorem witness_sparse_polytope_convex_comb :
    let v : Fin 4 → ℝ := ![1, 1 / 2, -1 / 2, 0]
    ∃ (L : ℕ) (lam : Fin L → ℝ) (u : Fin L → Fin 4 → ℝ),
      (∀ ℓ, 0 ≤ lam ℓ) ∧
      (∑ ℓ : Fin L, lam ℓ) = 1 ∧
      (∑ ℓ : Fin L, lam ℓ • u ℓ) = v ∧
      ∀ ℓ : Fin L,
        IsSparse 2 (u ℓ) ∧
          (∀ j : Fin 4, u ℓ j = 0 ∨ u ℓ j = 1 ∨ u ℓ j = -1) ∧
          l2NormSq (u ℓ) ≤ 2 := by
  dsimp only
  let v : Fin 4 → ℝ := ![1, 1 / 2, -1 / 2, 0]
  have hl1 : l1Norm v ≤ ((2 : ℕ) : ℝ) * 1 := by
    simp only [l1Norm, Fin.sum_univ_four, v]
    norm_num
  have hlinf : ∀ j : Fin 4, |v j| ≤ 1 := fun j => by
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [v]
      norm_num
  obtain ⟨L, lam, u, h0, h1, hsum, hok⟩ :=
    exists_sparse_polytope_convex_comb (k := 2) (β := 1)
      Finset.univ v (fun j hj => absurd (Finset.mem_univ j) hj) hl1 hlinf
  refine ⟨L, lam, u, h0, h1, hsum, fun ℓ => ?_⟩
  obtain ⟨hsp, _, hval, hl2⟩ := hok ℓ
  exact ⟨hsp, hval, by simpa only [Nat.cast_ofNat, one_pow, mul_one] using hl2⟩

/-- Degenerate `k = 0` boundary witness for `exists_sparse_polytope_convex_comb`. -/
theorem witness_sparse_polytope_zero :
    ∃ (L : ℕ) (lam : Fin L → ℝ) (u : Fin L → Fin 2 → ℝ),
      (∀ ℓ, 0 ≤ lam ℓ) ∧ (∑ ℓ : Fin L, lam ℓ) = 1 ∧
      (∑ ℓ : Fin L, lam ℓ • u ℓ) = 0 ∧ ∀ ℓ, IsSparse 0 (u ℓ) := by
  have hl1 : l1Norm (0 : Fin 2 → ℝ) ≤ ((0 : ℕ) : ℝ) * 1 := by
    rw [(l1Norm_eq_zero_iff 0).mpr rfl]
    norm_num
  obtain ⟨L, lam, u, h0, h1, hsum, hok⟩ :=
    exists_sparse_polytope_convex_comb (k := 0) (β := 1) Finset.univ (0 : Fin 2 → ℝ)
      (fun _ _ => rfl) hl1 (fun _ => by simp only [Pi.zero_apply, abs_zero]; norm_num)
  exact ⟨L, lam, u, h0, h1, hsum, fun ℓ => (hok ℓ).1⟩

/-! ### 3. Davies–Gribonval exact `1 / √2` and perturbed `1 / √2 + ε` counterexample witnesses -/

/-- Concrete `s = 1` (`3 × 4`) and `s = 2` (`7 × 8`) exact `δ_{2s} = 1 / √2` and strict
`δ_{2s} = 1 / √2 + 1 / 10` counterexamples exercising `daviesGribonvalMatrix_sharp_failure` and
`daviesGribonvalPerturbed_strict_failure`. -/
theorem witness_davies_gribonval_counterexamples :
    (HasRIP (daviesGribonvalMatrix 1) 2 (1 / Real.sqrt 2) ∧
      (∀ δ : ℝ, δ < 1 / Real.sqrt 2 → ¬ HasRIP (daviesGribonvalMatrix 1) 2 δ) ∧
      ¬ HasNullSpaceProperty (daviesGribonvalMatrix 1) 1) ∧
    (HasRIP (daviesGribonvalMatrix 2) 4 (1 / Real.sqrt 2) ∧
      (∀ δ : ℝ, δ < 1 / Real.sqrt 2 → ¬ HasRIP (daviesGribonvalMatrix 2) 4 δ) ∧
      ¬ HasNullSpaceProperty (daviesGribonvalMatrix 2) 2) ∧
    (HasRIP (daviesGribonvalShifted 1 (min 1 ((1 / 10 : ℝ) / 4))) 2 (1 / Real.sqrt 2 + 1 / 10) ∧
      ∃ x z : Fin 4 → ℝ,
        IsSparse 1 x ∧ x ≠ 0 ∧
          (daviesGribonvalShifted 1 (min 1 ((1 / 10 : ℝ) / 4))).mulVec z =
            (daviesGribonvalShifted 1 (min 1 ((1 / 10 : ℝ) / 4))).mulVec x ∧
          l1Norm z < l1Norm x ∧
          ¬ IsBasisPursuitSol (daviesGribonvalShifted 1 (min 1 ((1 / 10 : ℝ) / 4)))
            ((daviesGribonvalShifted 1 (min 1 ((1 / 10 : ℝ) / 4))).mulVec x) x) := by
  obtain ⟨hrip1, htight1, hnot1, _⟩ := daviesGribonvalMatrix_sharp_failure (s := 1) (by decide)
  obtain ⟨hrip2, htight2, hnot2, _⟩ := daviesGribonvalMatrix_sharp_failure (s := 2) (by decide)
  obtain ⟨hripP, x, z, hsp, hne, hAz, hlt, hnotBP⟩ :=
    daviesGribonvalPerturbed_strict_failure (s := 1) (by decide) (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨⟨hrip1, htight1, hnot1⟩, ⟨hrip2, htight2, hnot2⟩,
    ⟨hripP, x, z, hsp, hne, hAz, hlt, hnotBP⟩⟩

/-! ### 4. Non-orthogonal IHT and CoSaMP finite-step geometric contraction witnesses -/

/-- Non-orthogonal `5 × 6` simplex ETF (`δ₃ = 2 / 5 < 1 / 2`) exercising `ihtIter_contraction`
at `t = 3`. -/
theorem witness_iht_contraction :
    let A₃ := simplexSensingMatrix 3
    let x₃ : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
    IsSparse 1 (ihtIter A₃ (A₃.mulVec x₃) 1 3) ∧
      l2Norm (ihtIter A₃ (A₃.mulVec x₃) 1 3 - x₃) ≤
        (2 * (2 / 5 : ℝ)) ^ 3 * l2Norm x₃ +
          2 * Real.sqrt (1 + 2 / 5) / (1 - 2 * (2 / 5)) * 0 := by
  dsimp only
  let A₃ := simplexSensingMatrix 3
  let x₃ : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
  obtain ⟨hunit3, hμ3, _, _, _⟩ := simplexSensingMatrix_sharp_failure (s := 3) (by decide)
  have hrip3 : HasRIP A₃ 3 (2 / 5) := by
    have h := hasRIP_of_mutualCoherence (s := 3) hunit3 (by decide)
    have hμ3_real : (mutualCoherence A₃).toReal = 1 / 5 := by
      have hμ' : mutualCoherence A₃ = (1 : ℝ≥0∞) / 5 := by
        simpa only [A₃, show (2 * 3 - 1 : ℕ) = 5 from rfl, Nat.cast_ofNat] using hμ3
      rw [hμ', ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    have hc : ((3 : ℕ) - 1 : ℝ) * (mutualCoherence A₃).toReal = 2 / 5 := by
      rw [hμ3_real]
      norm_num
    change HasRIP A₃ 3 (((3 : ℕ) - 1 : ℝ) * (mutualCoherence A₃).toReal) at h
    rwa [hc] at h
  have hsp3 : IsSparse 1 x₃ := by
    refine ⟨{0}, by decide, fun j hj => ?_⟩
    match j with
    | ⟨0, _⟩ => exact absurd (by decide : (0 : Fin 6) ∈ ({0} : Finset (Fin 6))) hj
    | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  have he3 : l2Norm (A₃.mulVec x₃ - A₃.mulVec x₃) ≤ 0 := by
    rw [sub_self, (l2Norm_eq_zero_iff 0).mpr rfl]
  exact ihtIter_contraction (s := 1) hrip3 (by norm_num) hsp3 he3 3

/-- Non-orthogonal `11 × 12` simplex ETF (`δ₄ = 3 / 11`, `2 δ₄² + 3 δ₄ < 1`) exercising
`cosampIter_contraction` at `t = 2`. -/
theorem witness_cosamp_contraction :
    let A₆ := simplexSensingMatrix 6
    let x₆ : Fin 12 → ℝ := fun j => if j = 0 then 1 else 0
    IsSparse 1 (cosampIter A₆ (A₆.mulVec x₆) 1 2) ∧
      0 ≤ cosampRho (3 / 11) ∧ cosampRho (3 / 11) < 1 ∧
      l2Norm (cosampIter A₆ (A₆.mulVec x₆) 1 2 - x₆) ≤
        (cosampRho (3 / 11)) ^ 2 * l2Norm x₆ +
          cosampNoiseStep (3 / 11) / (1 - cosampRho (3 / 11)) * 0 := by
  dsimp only
  let A₆ := simplexSensingMatrix 6
  let x₆ : Fin 12 → ℝ := fun j => if j = 0 then 1 else 0
  obtain ⟨hunit6, hμ6, _, _, _⟩ := simplexSensingMatrix_sharp_failure (s := 6) (by decide)
  have hrip4 : HasRIP A₆ 4 (3 / 11) := by
    have h := hasRIP_of_mutualCoherence (s := 4) hunit6 (by decide)
    have hμ6_real : (mutualCoherence A₆).toReal = 1 / 11 := by
      have hμ' : mutualCoherence A₆ = (1 : ℝ≥0∞) / 11 := by
        simpa only [A₆, show (2 * 6 - 1 : ℕ) = 11 from rfl, Nat.cast_ofNat] using hμ6
      rw [hμ', ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    have hc : ((4 : ℕ) - 1 : ℝ) * (mutualCoherence A₆).toReal = 3 / 11 := by
      rw [hμ6_real]
      norm_num
    change HasRIP A₆ 4 (((4 : ℕ) - 1 : ℝ) * (mutualCoherence A₆).toReal) at h
    rwa [hc] at h
  have hsp6 : IsSparse 1 x₆ :=
    ⟨{0}, by decide, fun j hj => by
      have hne : j ≠ 0 := fun h => hj (by rw [h]; exact Finset.mem_singleton_self 0)
      simp only [x₆, ite_eq_right hne]⟩
  have he6 : l2Norm (A₆.mulVec x₆ - A₆.mulVec x₆) ≤ 0 := by
    rw [sub_self, (l2Norm_eq_zero_iff 0).mpr rfl]
  exact cosampIter_contraction (s := 1) hrip4 (by norm_num) hsp6 he6 2

end CslibFrontierTests.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery

/-! ## Tests for `CslibFrontier.Foundations.Analysis.CompressedSensing.WelchAndDeVoreCoherence` -/
namespace CslibFrontierTests.Foundations.Analysis.CompressedSensing.WelchAndDeVoreCoherence

open Cslib.CompressedSensing
open scoped ENNReal

/-! ### 1. Welch coherence lower bound and ETF equality on `simplexSensingMatrix 2` -/

/-- Concrete `3 × 4` regular-tetrahedron ETF (`simplexSensingMatrix 2`) attaining equality in
`welch_le_mutualCoherence` and satisfying `mutualCoherence_eq_welch_iff_etf`. -/
example :
    let A := simplexSensingMatrix 2
    ENNReal.ofReal (Real.sqrt (((4 : ℝ) - 3) / ((3 : ℝ) * ((4 : ℝ) - 1)))) ≤ mutualCoherence A ∧
      A * A.transpose = ((4 : ℝ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      ∀ j k : Fin 4, j ≠ k →
        |colInner A j k| = Real.sqrt (((4 : ℝ) - 3) / ((3 : ℝ) * ((4 : ℝ) - 1))) := by
  dsimp only
  let A := simplexSensingMatrix 2
  obtain ⟨hunit, hμ, _, _, _⟩ := simplexSensingMatrix_sharp_failure (s := 2) (by decide)
  have hμ_val : mutualCoherence A =
      ENNReal.ofReal (Real.sqrt (((4 : ℝ) - 3) / ((3 : ℝ) * ((4 : ℝ) - 1)))) := by
    have h1 : mutualCoherence A = (1 : ℝ≥0∞) / 3 := by
      simpa only [A, show (2 * 2 - 1 : ℕ) = 3 from rfl, Nat.cast_ofNat] using hμ
    have h2 : ENNReal.ofReal (Real.sqrt (((4 : ℝ) - 3) / ((3 : ℝ) * ((4 : ℝ) - 1)))) =
        (1 : ℝ≥0∞) / 3 := by
      have hsq : ((4 : ℝ) - 3) / ((3 : ℝ) * ((4 : ℝ) - 1)) = (1 / 3) ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      simpa only [Nat.cast_one, Nat.cast_ofNat] using ENNReal.ofReal_div_natCast 1 3 (by decide)
    exact h1.trans h2.symm
  have h4 : ((2 * 2 : ℕ) : ℝ) = 4 := by norm_num
  have h3 : ((2 * 2 - 1 : ℕ) : ℝ) = 3 := by norm_num
  have hwelch : ENNReal.ofReal (Real.sqrt (((4 : ℝ) - 3) / ((3 : ℝ) * ((4 : ℝ) - 1)))) ≤
      mutualCoherence A := by
    have h := welch_le_mutualCoherence hunit (by decide : 2 * 2 - 1 < 2 * 2)
    simpa only [h4, h3] using h
  have hetf := (mutualCoherence_eq_welch_iff_etf hunit (by decide : 2 * 2 - 1 < 2 * 2)).mp (by
    simpa only [h4, h3] using hμ_val)
  simpa only [h4, h3] using ⟨hwelch, hetf⟩

/-! ### 2. DeVore prime-field Reed–Solomon sensing matrix witnesses -/

/-- Small-prime witnesses at `p = 2` (`r = 1`), `p = 3` (`r = 2`), `p = 5` (`r = 1`, `s = 2` RIP
and exact NSP/OMP recovery), and composite `p = 4` unit-column check. -/
example :
    (devoreBinaryMatrix 5 1 0 0 = 0 ∨ devoreBinaryMatrix 5 1 0 0 = 1) ∧
      HasUnitCols (devoreMatrix 4 1) ∧
      HasUnitCols (devoreMatrix 5 1) ∧
      mutualCoherence (devoreMatrix 2 1) = (1 : ℝ≥0∞) / 2 ∧
      mutualCoherence (devoreMatrix 3 2) = (2 : ℝ≥0∞) / 3 ∧
      mutualCoherence (devoreMatrix 5 1) ≤ (1 : ℝ≥0∞) / 5 ∧
      mutualCoherence (devoreMatrix 5 1) = (1 : ℝ≥0∞) / 5 ∧
      HasRIP (devoreMatrix 5 1) 2 (((2 : ℝ) - 1) * 1 / 5) ∧
      HasNullSpaceProperty (devoreMatrix 5 1) 2 ∧
      ∀ x : Fin (5 ^ (1 + 1)) → ℝ, IsSparse 2 x →
        ompRun (devoreMatrix 5 1) ((devoreMatrix 5 1).mulVec x) 2 = x := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hrip, hrec⟩ := devoreMatrix_rip_and_recovery 5 1 2
  obtain ⟨hnsp, homp⟩ := hrec (by decide)
  exact ⟨devoreBinaryMatrix_entry_zero_or_one 5 1 0 0,
    devoreMatrix_hasUnitCols 4 1 (by decide),
    devoreMatrix_hasUnitCols 5 1 (by decide),
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using
      devoreMatrix_mutualCoherence_eq 2 1 (by decide),
    by simpa only [Nat.cast_ofNat] using devoreMatrix_mutualCoherence_eq 3 2 (by decide),
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using devoreMatrix_mutualCoherence_le 5 1,
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using
      devoreMatrix_mutualCoherence_eq 5 1 (by decide),
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using hrip (by decide),
    hnsp, homp⟩

/-- Genuinely underdetermined (`49 × 343`, `m < N`) DeVore matrix witness at `(p = 7, r = 2, s = 2)`
with `μ = 2 / 7`, RIP `2 / 7`, `HasNullSpaceProperty`, and exact `ompRun` recovery
(`2 * 2 * 2 = 8 < 9 = 7 + 2`). -/
example :
    mutualCoherence (devoreMatrix 7 2) = (2 : ℝ≥0∞) / 7 ∧
      HasRIP (devoreMatrix 7 2) 2 (((2 : ℝ) - 1) * 2 / 7) ∧
      HasNullSpaceProperty (devoreMatrix 7 2) 2 ∧
      ∀ x : Fin (7 ^ (2 + 1)) → ℝ, IsSparse 2 x →
        ompRun (devoreMatrix 7 2) ((devoreMatrix 7 2).mulVec x) 2 = x := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨hrip, hrec⟩ := devoreMatrix_rip_and_recovery 7 2 2
  obtain ⟨hnsp, homp⟩ := hrec (by decide)
  exact ⟨by simpa only [Nat.cast_ofNat] using devoreMatrix_mutualCoherence_eq 7 2 (by decide),
    by simpa only [Nat.cast_ofNat] using hrip (by decide),
    hnsp, homp⟩

end CslibFrontierTests.Foundations.Analysis.CompressedSensing.WelchAndDeVoreCoherence
