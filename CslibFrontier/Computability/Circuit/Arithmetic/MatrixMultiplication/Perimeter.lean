/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.AdditiveSpectrum
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.MatrixMultiplication
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.WirePower

/-!
# The division-free matrix multiplication exponent as a maximum perimeter

At three sites, let `P` be the sum of the three wire prices per bit and `D` the price per bit
of one label shared by all three. Then `P ≤ omega K * D`, so `P / D ≤ omega K` when `D > 0`.
This is the division-free version of the geometric step proposed in #9127, following
[OpenAI][OpenAI2026MatrixExponentNineFourths], §1.3, p. 3.

The converse uses Strassen duality [Strassen1988]. Every power of the binary triangle is
a matrix product of the corresponding side length. Its rank lower bound therefore supplies
one additive spectral point attaining the exponent (`isGreatest_perimeter`). This is the
maximum clause of [AlmanLi2026], Proposition 9. The coordinates in Definition 8 are the
exponents of the row, inner and column wires. The numerical lower bound remains open in #9127.

The rates here are base-two logarithms of spectral values at binary wires and binary shared
labels. Changing their common price scale preserves the inequality. At positive rate,
normalization makes the placement point additive (`SpectralSpace.point_isAdditive`), so its
wire exponents obey the same maximum formula.
Frontier's `omega` counts gates in division-free formal circuits. Applying the bound to the paper's
formal rational circuits with division requires a separate theorem identifying the exponents.
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

/-- Division-free perimeter comparison. The perimeter of three sites is at most Frontier's
division-free circuit exponent times the shared-label rate. This includes coincident sites and
zero shared-label rate. A positive rate gives a ratio lower bound for `omega K`. -/
theorem perimeter_le_omega_mul_unitExponent {K : Type*} {I : Type} [CommSemiring K]
    [Fintype I] [DecidableEq I] (F : PartyTensor.SpectralPoint K I) (a b c : I) :
    F.wireExponent a c + F.wireExponent a b + F.wireExponent b c ≤
      omega K * F.unitExponent ![a, b, c] := by
  have := F.nontrivial
  have : Nonempty I := ⟨a⟩
  let D := F.unitExponent ![a, b, c]
  -- Every exponent strictly above the infimum has a finite rank witness.
  apply ge_of_tendsto (x := nhdsWithin (omega K) (Set.Ioi (omega K)))
    (continuous_id.mul_const D).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  obtain ⟨n, r, hn, hr, hcost⟩ := (omega_lt_iff_exists_rank K).mp hτ
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  apply (Real.rpow_le_rpow_left_iff hn₁).mp
  rw [Real.rpow_mul (zero_lt_one.trans hn₁).le]
  have hP := F.wireProduct_le_of_rank_mm a b c hn₀ hn₀ hn₀ hr
  rw [← Real.rpow_add (zero_lt_one.trans hn₁), ← Real.rpow_add (zero_lt_one.trans hn₁)] at hP
  exact hP.trans (Real.rpow_le_rpow (Nat.cast_nonneg r) hcost.le (F.unitExponent_nonneg _))

open PartyTensor
open scoped NNReal

/-- The division-free exponent is the **maximum** perimeter of an additive spectral point
on three parties. Additivity sets the shared-label rate to one. One point witnesses the
bound simultaneously for every matrix size. -/
theorem isGreatest_perimeter (K : Type*) [Field K] :
    IsGreatest (Set.range fun F : AdditiveSpectralPoint K (Fin 3) =>
      F.toSpectralPoint.wireExponent 0 2 + F.toSpectralPoint.wireExponent 0 1 +
        F.toSpectralPoint.wireExponent 1 2) (omega K) := by
  have upper (F : AdditiveSpectralPoint K (Fin 3)) :
      F.toSpectralPoint.wireExponent 0 2 + F.toSpectralPoint.wireExponent 0 1 +
        F.toSpectralPoint.wireExponent 1 2 ≤ omega K := by
    have hs : Function.Surjective (![0, 1, 2] : Fin 3 → Fin 3) := by
      intro i
      exact ⟨i, by fin_cases i <;> rfl⟩
    simpa only [F.unitExponent_of_surjective hs, mul_one] using
      perimeter_le_omega_mul_unitExponent F.toSpectralPoint 0 1 2
  refine ⟨?_, Set.forall_mem_range.mpr upper⟩
  let u : Fin 3 → Fin 3 := ![0, 0, 1]
  let v : Fin 3 → Fin 3 := ![2, 1, 2]
  let t := binaryWireProduct K u v (fun _ => 1)
  let a : ℝ≥0 := ⟨(2 : ℝ) ^ omega K, by positivity⟩
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) (by linarith [two_le_omega K])
  -- The n-th power is the triangle of side 2^n, even at n = 0.
  have lower (n m : ℕ) (h : t ^ n ≤ unit K (Fin 3) m) : a ^ n ≤ m := by
    have hw := (antisymmRel_wires_pow (K := K) u v (fun _ => 1) n).ge.trans h
    have hd : (fun _ : Fin 3 => 2 ^ (n * 1)) = ![2 ^ n, 2 ^ n, 2 ^ n] := by
      funext i
      fin_cases i <;> simp
    rw [hd] at hw
    have hr := (wires_le_unit_iff_rank_mm K _ _ _).mp hw
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_pow, NNReal.coe_natCast]
    change ((2 : ℝ) ^ omega K) ^ n ≤ _
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm, Real.rpow_natCast_mul (by norm_num)]
    simpa using rpow_omega_le_of_rank_mm hr
  obtain ⟨F, hF⟩ := (AdditiveSpectralPoint.exists_le_apply_iff_pow_le_unit ha).mpr lower
  refine ⟨F, le_antisymm (upper F) ?_⟩
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp
  change (2 : ℝ) ^ omega K ≤ F.toSpectralPoint t at hF
  unfold t at hF
  rw [SpectralPoint.apply_wires_two_pow] at hF
  simpa [Fin.sum_univ_three, u, v] using hF

/-- In a compatible spectral space, the shared-bit rate of three sites controls their
perimeter. No division by the rate is needed, even at coincident sites. -/
theorem perimeter_le_omega_mul_delta {K X : Type*} [Field K] [PseudoMetricSpace X]
    [DecidableEq X] (S : SpectralSpace K X) (z : Fin 3 → X) :
    dist (z 0) (z 2) + dist (z 0) (z 1) + dist (z 1) (z 2) ≤
      omega K * S.delta (Finset.univ.image z) := by
  have hw (i j : Fin 3) : S.delta (Finset.univ.image z) * (S.point z).wireExponent i j =
      dist (z i) (z j) := S.toPricedSpace_hasExactWirePrices.wire_eq_dist z i j
  rw [← hw, ← hw, ← hw, ← mul_add, ← mul_add, mul_comm (omega K)]
  rcases (S.delta_nonneg (Finset.univ.image z)).eq_or_lt with hd | hd
  · simp [← hd]
  exact mul_le_mul_of_nonneg_left ((isGreatest_perimeter K).2
    ⟨AdditiveSpectralPoint.ofIsAdditive _ (S.point_isAdditive z hd), rfl⟩) hd.le

end Cslib.Circuits.Arithmetic.MatrixMultiplication
