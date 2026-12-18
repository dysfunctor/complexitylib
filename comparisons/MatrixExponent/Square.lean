/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (comparison with OpenAI's matrix exponent library)

import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Characteristic
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Compression
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.NineQuarters
import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.ManyListTransfer
import MatrixExponent.Tagged
import OAI.LinearAlgebra.MatrixExponent.RankCriterion
import OAI.LinearAlgebra.MatrixExponent.Rounds.Installation

/-!
# The square exponent from compression and joint distinctness hardness

Over a finite field, a strict saving gives shared prices via a finite rank witness.
OpenAI's compression construction then produces smaller networks for tensor powers.
Frontier's iteration contradicts the volume lower bound obtained from tagged hardness.
Finite specialization carries the lower bound to all nontrivial commutative rings.
-/

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Frontier.OpenBitNetwork Boolean.ElementDistinctness

/-- OpenAI's compression construction applies to a strict saving in the formal circuit
model. The decoder has the output position first, hence the transposed coefficients. -/
private theorem compression_of_saving {K : Type} [Field K] [Finite K]
    (h : omega K < 9 / 4) : HasTensorPowerCompression K := by
  obtain ⟨n, r, hn, ⟨a, b, c, he⟩, hs⟩ := (omega_lt_iff_exists_rank K).mp h
  apply hasTensorPowerCompression_of_compresses
  apply OAI.LinearAlgebra.MatrixExponent.compresses_of_shared_price
  apply OAI.LinearAlgebra.MatrixExponent.shared_of_saving
  refine OAI.LinearAlgebra.MatrixExponent.omega_lt_of_rank hn ?_ hs
  refine ⟨a, b, c.transpose, fun x y z => ?_⟩
  exact (Tensor.restrict_unit a b c x y z).symm.trans congr($he x y z)

/-- The lower bound of [OpenAI2026MatrixExponentNineFourths, Proposition 2.3] for the
formal division-free exponent, extended by finite specialization to nonzero commutative rings. -/
theorem nine_quarters_le_omega (K : Type*) [CommRing K] [Nontrivial K] : 9 / 4 ≤ omega K :=
  le_omega_of_forall_finite_field (fun F _ _ =>
    nine_quarters_le_omega_of_network_bounds F compression_of_saving
      (exists_batchVolume_lower_of_taggedPermutation_lower
        (taggedPermutationHard_of_finiteField F))) K

/-- Over every field, square matrix multiplication by division-free arithmetic circuits
computing formal polynomials has exponent `9/4` [OpenAI2026MatrixExponentNineFourths]. -/
theorem omega_eq_nine_quarters (K : Type*) [Field K] : omega K = 9 / 4 :=
  le_antisymm (omega_le_nine_quarters K) (nine_quarters_le_omega K)

/-- The integer rank bound of [OpenAI2026MatrixExponentNineFourths, Corollary 1.2]
for square matrix multiplication over a nonzero commutative ring. -/
theorem pow_nine_le_pow_four_of_rank_mm {K : Type*} [CommRing K] [Nontrivial K] {n r : ℕ}
    (hn : 2 ≤ n) (h : Tensor.Rank r (Tensor.mm n n n : Tensor K _ _ _)) : n ^ 9 ≤ r ^ 4 :=
  (div_le_omega_iff_rank_pow K 9 4 (by decide)).mp
    (by simpa using nine_quarters_le_omega K) n r hn h

/-- Over a nonzero commutative ring, any division-free circuit computing the square matrix
product as formal polynomials needs at least half of `n ^ (9/4)` nonscalar multiplications. -/
theorem ComputesMatMul.nine_quarters_le_two_mul_nonscalarMulCost {K : Type*} [CommRing K]
    [Nontrivial K] {n : ℕ} {C : Circuit (arithSignature K) (n * n + n * n) (n * n)}
    (hc : ComputesMatMul K C) :
    (n : ℝ) ^ (9 / 4 : ℝ) ≤ 2 * (C.nonscalarMulCost : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow (by norm_num : (9 / 4 : ℝ) ≠ 0)]
  exact (le_omega_iff_forall_nonscalarMulCost K _).mp (nine_quarters_le_omega K) n hn C hc

end Cslib.Circuits.Arithmetic.MatrixMultiplication
