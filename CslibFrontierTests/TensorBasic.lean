/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.LinearAlgebra.Tensor.GeometricBorderRank
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Polynomial
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Primal
import Mathlib.Algebra.Field.ZMod

/-! # Finite tensors: checked instances

The bilinear map of `mm 2 2 2` on the entries of two `2 × 2` matrices is their product, the full
product tensor `full 2 2` multiplies `1 + 2 z` by `3 + 4 z` into `3 + 10 z + 8 z ^ 2`, the unit
tensor is the diagonal, the trivial rank bounds `Rank 8 (mm 2 2 2)` and `Rank 3 (full 2 2)`
are instances of `rank_mm` and `rank_full`, Strassen's algorithm is a checked witness of
`Rank 7 (mm 2 2 2)`, and the primal packing has a nonvacuous instance. -/

set_option linter.privateModule false

namespace CslibFrontierTests.TensorBasic

open Cslib.Tensor

/-- `unit 2` is the diagonal tensor. -/
example :
    (unit 2 : Cslib.Tensor ℚ _ _ _) 0 0 0 = 1 ∧ (unit 2 : Cslib.Tensor ℚ _ _ _) 0 1 0 = 0 := by
  simp [unit]

/-- The entry `(0, 1)` of a `2 × 2` matrix product, through `bil_mm`:
`[[1, 2], [3, 4]] * [[5, 6], [7, 8]]` has entry `(0, 1)` equal to `1 * 6 + 2 * 8 = 22`. -/
example :
    (mm 2 2 2 : Cslib.Tensor ℚ _ _ _).bil (fun p => ![![1, 2], ![3, 4]] p.1 p.2)
      (fun p => ![![5, 6], ![7, 8]] p.1 p.2) (0, 1) = 22 := by
  rw [bil_mm]
  simp [Fin.sum_univ_two]
  norm_num

/-- `(1 + 2 z) (3 + 4 z) = 3 + 10 z + 8 z ^ 2`: the coefficient `1` of the full product. -/
example : (full 2 2 : Cslib.Tensor ℚ _ _ _).bil ![1, 2, 0] ![3, 4, 0] 1 = 10 := by
  simp [bil, full, Fin.sum_univ_succ]
  norm_num

/-- The trivial algorithm for `2 × 2` matrices uses `8` multiplications. -/
example : Rank 8 (mm 2 2 2 : Cslib.Tensor ℚ _ _ _) :=
  rank_mm 2 2 2

/-- Multiplying two linear polynomials needs at most `3` multiplications (evaluation at three
points). -/
example : Rank 3 (full 2 2 : Cslib.Tensor ℚ _ _ _) :=
  rank_full 2 2

/-- The middle product has the same rank bound. -/
example : Rank 3 (mid 2 2 : Cslib.Tensor ℚ _ _ _) :=
  rank_mid 2 2

/-- The seven products already suffice over the rationals. -/
example : Rank 7 (mm 2 2 2 : Cslib.Tensor ℚ _ _ _) :=
  rank_seven_mm_two_iff.mpr (AddGroup.isAddUnit _)

/-- The primal packing at `a = b = 1`, `c = 2`, `t = 1` (`c t = 2 ≥ a + 2 b - 1 = 2`): three
full products and one middle product of length-one polynomials from two full products
`Full_{1,2}`. -/
example : IsSLDegen (K := ℚ) (Fin.castLE (by omega)) 1 (slSum (primalTargets 1 1 2))
    (slSum fun _ : Fin 2 => full 1 (1 + 1)) :=
  isSLDegen_primal le_rfl le_rfl le_rfl (by norm_num)

/-- A row times a `3 × 5` matrix has geometric border rank exactly fifteen even over
the two-element field. Counting its five output entries alone gives a weaker lower bound. -/
example : GeometricBorderRankLE 15 (mm 1 3 5 : Cslib.Tensor (ZMod 2) _ _ _) ∧
    ¬GeometricBorderRankLE 14 (mm 1 3 5 : Cslib.Tensor (ZMod 2) _ _ _) := by
  refine ⟨(rank_mm 1 3 5).geometricBorderRankLE, fun h => ?_⟩
  have hle := pairProducts_le_of_geometricBorderRank_mm (by decide) (by decide) (by decide) h
  norm_num at hle

/-- With no shared index the product vanishes, even though the output still has twenty entries. -/
example : GeometricBorderRankLE 0 (mm 4 0 5 : Cslib.Tensor (ZMod 2) _ _ _) := by
  simpa using (rank_mm (R := ZMod 2) 4 0 5).geometricBorderRankLE

/-- Every polynomial vanishing on the rank locus vanishes at a geometric border-rank witness. -/
example {K X Y Z : Type*} [Field K] {r : ℕ} {T : Cslib.Tensor K X Y Z}
    (h : GeometricBorderRankLE r T) (f : MvPolynomial (X × Y × Z) (AlgebraicClosure K))
    (hf : ∀ v : X × Y × Z → AlgebraicClosure K, Rank r (fun x y z => v (x, y, z)) →
      MvPolynomial.aeval v f = 0) :
    MvPolynomial.aeval (fun ⟨x, y, z⟩ => algebraMap K (AlgebraicClosure K) (T x y z)) f = 0 :=
  MvPolynomial.mem_zeroLocus_iff.mp h f (MvPolynomial.mem_vanishingIdeal_iff.mpr hf)

end CslibFrontierTests.TensorBasic
