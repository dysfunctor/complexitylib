/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Perimeter
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Triangle
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.Curvature

/-!
# A complete CAT(0) space attaining the matrix multiplication exponent

This is an original deduction from the maximum perimeter formula and the price-preserving
realization of a finite spectral point. The realization preserves the price of the
binary diagonal as well as the pairwise distances.

The spaces carry a compatible spectral system over the given field. The theorem makes
no assertion about arbitrary CAT(0) metrics or the numerical value of the exponent.
The sharp comparison below is a deduction using the perimeter-two realization and the
semiperimeter inequality. For two compatible triangles with the same pairwise distances
and positive denominator, the largest ratio of shared-bit prices is `omega K / 2`.
Thus a ratio of at least `9/8` would give a `9/4` circuit lower bound.
A discrepancy is possible precisely when `2 < omega K`.

Even noisy measurements admit a sharp bound. For relative error at most `η < 1` on every
distance, the possible measured perimeters per unit price lie between `2 (1 - η)` and
`omega K (1 + η)`. Both extremes admit the same observed distance matrix after rescaling
one triangle. This gives the optimal uniform relative error in `isLeast_trianglePriceErrors`.
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.CAT0 PartyTensor

/-- Realization on three sites retains the shared-bit price as well as the wire metric. -/
private theorem realize_triangle {K : Type} [Field K] (F : SpectralPoint K (Fin 3)) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteCAT0Space X) (_ : DecidableEq X)
      (S : SpectralSpace K X) (z : Fin 3 → X),
      (∀ a b, dist (z a) (z b) = F.wireExponent a b) ∧
      S.delta (Finset.univ.image z) = Real.logb 2 (F (unit K (Fin 3) 2)) := by
  obtain ⟨X, m, hX, e, S, z, hd, hp⟩ :=
    Separation.Curvature.exists_completeCAT0Space_of_spectralPoint F
  refine ⟨X, m, hX, e, S, z, hd, ?_⟩
  have h : (unit K (Fin 3) 2).entry (fun _ => (0 : Fin 2)) ≠ 0 := by
    rw [unit_entry_of fun _ _ => rfl]
    exact one_ne_zero
  rw [Real.logb, eq_div_iff (Real.log_pos one_lt_two).ne', ← S.price_unit_two]
  exact hp _ _ h

/-- The division-free matrix multiplication exponent is the greatest perimeter of three
sites with unit shared-bit rate in a complete CAT(0) spectral space over the field. -/
theorem isGreatest_cat0_perimeter (K : Type) [Field K] :
    IsGreatest {r : ℝ | ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteCAT0Space X)
      (_ : DecidableEq X) (S : SpectralSpace K X) (z : Fin 3 → X),
      S.delta (Finset.univ.image z) = 1 ∧
      dist (z 0) (z 2) + dist (z 0) (z 1) + dist (z 1) (z 2) = r} (omega K) := by
  constructor
  · obtain ⟨F, hF⟩ := (isGreatest_perimeter K).1
    obtain ⟨X, m, hX, e, S, z, hd, hp⟩ := realize_triangle F.toSpectralPoint
    refine ⟨X, m, hX, e, S, z, ?_, by simpa only [hd] using hF⟩
    rw [hp, F.toSpectralPoint_apply, F.map_unit]
    simp
  · rintro _ ⟨X, m, hX, e, S, z, h, rfl⟩
    simpa only [h, mul_one] using perimeter_le_omega_mul_delta S z

/-- Complete CAT(0) spectral spaces give an exact geometric criterion for the uniform
nonscalar multiplication bound. One triangle works simultaneously at all positive sizes. -/
theorem nonscalarMulCost_bound_iff_exists_cat0_triangle (K : Type) [Field K] (τ : ℝ) :
    (∀ n : ℕ, 1 ≤ n → ∀ C : Circuit (arithSignature K) (n * n + n * n) (n * n),
      ComputesMatMul K C → (n : ℝ) ^ τ ≤ 2 * (C.nonscalarMulCost : ℝ)) ↔
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteCAT0Space X)
      (_ : DecidableEq X) (S : SpectralSpace K X) (z : Fin 3 → X),
      S.delta (Finset.univ.image z) = 1 ∧
      τ ≤ dist (z 0) (z 2) + dist (z 0) (z 1) + dist (z 1) (z 2) := by
  rw [← le_omega_iff_forall_nonscalarMulCost]
  obtain ⟨⟨X, m, hX, e, S, z, h, he⟩, upper⟩ := isGreatest_cat0_perimeter K
  refine ⟨fun hτ => ⟨X, m, hX, e, S, z, h, hτ.trans_eq he.symm⟩, ?_⟩
  rintro ⟨Y, g, hY, d, Q, w, hw, ht⟩
  exact ht.trans (upper ⟨Y, g, hY, d, Q, w, hw, rfl⟩)

/-- Ratios of shared-bit prices for two triples with identical pairwise distances.
Their ambient complete CAT(0) spectral spaces can differ. The denominator must be positive. -/
@[expose] def trianglePriceRatios (K : Type) [Field K] : Set ℝ :=
  {r | ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteCAT0Space X) (_ : DecidableEq X)
      (S : SpectralSpace K X) (z : Fin 3 → X)
      (Y : Type) (_ : MetricSpace Y) (_ : CompleteCAT0Space Y) (_ : DecidableEq Y)
      (T : SpectralSpace K Y) (w : Fin 3 → Y),
      (∀ i j, dist (z i) (z j) = dist (w i) (w j)) ∧ 0 < T.delta (Finset.univ.image w) ∧
      S.delta (Finset.univ.image z) / T.delta (Finset.univ.image w) = r}

/-- Realize the two extremal prices, with the cheaper triangle scaled by any factor
in `(0, 1]`. The scaling happens before realization, by taking a power of the point. -/
private theorem extremal_triangles (K : Type) [Field K] {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteCAT0Space X) (_ : DecidableEq X)
      (S : SpectralSpace K X) (z : Fin 3 → X)
      (Y : Type) (_ : MetricSpace Y) (_ : CompleteCAT0Space Y) (_ : DecidableEq Y)
      (T : SpectralSpace K Y) (w : Fin 3 → Y),
      (∀ i j, dist (w i) (w j) = c * dist (z i) (z j)) ∧
      S.delta (Finset.univ.image z) = 1 ∧ T.delta (Finset.univ.image w) = c * (2 / omega K) := by
  obtain ⟨F, hF⟩ := (isGreatest_perimeter K).1
  have hω : 0 < omega K := by linarith [two_le_omega K]
  have hs : 0 < 2 / omega K := by positivity
  have hs1 : 2 / omega K ≤ 1 := (div_le_one hω).mpr (two_le_omega K)
  let H := F.toSpectralPoint.rpow _ hs hs1
  have hp : H.wireExponent 0 2 + H.wireExponent 0 1 + H.wireExponent 1 2 = 2 := by
    simp only [H, SpectralPoint.wireExponent_rpow, ← mul_add, hF, div_mul_cancel₀ _ hω.ne']
  obtain ⟨G, hg, h02, h01, h12⟩ := SpectralPoint.exists_of_perimeter_two K
    (H.wireExponent_le_one _ _) (H.wireExponent_le_one _ _) (H.wireExponent_le_one _ _) hp
  obtain ⟨X, m, hX, e, S, z, hd, hS⟩ := realize_triangle G
  obtain ⟨Y, d, hY, f, T, w, hd', hT⟩ := realize_triangle (H.rpow c hc hc1)
  rw [hg, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)] at hS
  have hu : F.toSpectralPoint (unit K (Fin 3) 2) = 2 := by
    rw [F.toSpectralPoint_apply, F.map_unit]
    simp
  unfold H at hT
  rw [SpectralPoint.rpow_apply, SpectralPoint.rpow_apply, hu,
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
    Real.logb_self_eq_one (by norm_num), mul_one] at hT
  refine ⟨X, m, hX, e, S, z, Y, d, hY, f, T, w, ?_, hS, hT⟩
  intro i j
  rw [hd, hd', SpectralPoint.wireExponent_rpow]
  congr 1
  fin_cases i <;> fin_cases j <;>
    simp [G.wireExponent_self, H.wireExponent_self, G.wireExponent_comm 2 0,
      G.wireExponent_comm 2 1, G.wireExponent_comm 1 0, H.wireExponent_comm 2 0,
      H.wireExponent_comm 2 1, H.wireExponent_comm 1 0, h02, h01, h12]

/-- Among pairs of triples with matching distances, the maximum price ratio is half
the matrix multiplication exponent. The maximizing pair uses a point of maximum perimeter
and a second point on the perimeter-two face.
The statement does not assume a numerical lower bound on the exponent. -/
theorem isGreatest_trianglePriceRatios (K : Type) [Field K] :
    IsGreatest (trianglePriceRatios K) (omega K / 2) := by
  constructor
  · obtain ⟨X, m, hX, e, S, z, Y, d, hY, f, T, w, hd, hS, hT⟩ :=
      extremal_triangles K zero_lt_one le_rfl
    have hω : 0 < omega K := by linarith [two_le_omega K]
    refine ⟨X, m, hX, e, S, z, Y, d, hY, f, T, w, ?_, ?_, ?_⟩
    · exact fun i j => by simpa using (hd i j).symm
    · rw [hT]
      positivity
    · rw [hS, hT, one_mul, one_div, inv_div]
  · rintro _ ⟨X, m, hX, e, S, z, Y, d, hY, f, T, w, hd, ht, rfl⟩
    have h := S.two_mul_delta_le_perimeter z
    rw [hd, hd, hd] at h
    rw [div_le_iff₀ ht]
    linarith only [h, perimeter_le_omega_mul_delta T w]

/-- A shared-bit price ratio of at least `r` at identical wire distances is equivalent to
a uniform exponent-`2r` lower bound on nonscalar multiplications. -/
theorem nonscalarMulCost_bound_iff_exists_price_ratio (K : Type) [Field K] (r : ℝ) :
    (∀ n : ℕ, 1 ≤ n → ∀ C : Circuit (arithSignature K) (n * n + n * n) (n * n),
      ComputesMatMul K C → (n : ℝ) ^ (2 * r) ≤ 2 * (C.nonscalarMulCost : ℝ)) ↔
    ∃ t ∈ trianglePriceRatios K, r ≤ t := by
  rw [← le_omega_iff_forall_nonscalarMulCost]
  obtain ⟨h, hu⟩ := isGreatest_trianglePriceRatios K
  exact ⟨fun hr => ⟨_, h, by linarith⟩, fun ⟨_, ht, hr⟩ => by linarith [hu ht]⟩

/-- Achievable uniform relative errors for estimating the shared-bit price from a matrix of
wire distances measured to relative error `η`. One function must work on all triples in all
complete CAT(0) spectral spaces over `K`. Measurements may vary independently, and zero
distances and prices require exact zero. -/
@[expose] def trianglePriceErrors (K : Type) [Field K] (η : ℝ) : Set ℝ :=
  {ε | ∃ estimate : (Fin 3 → Fin 3 → ℝ) → ℝ,
    ∀ (X : Type) (_ : MetricSpace X) (_ : CompleteCAT0Space X) (_ : DecidableEq X)
      (S : SpectralSpace K X) (z : Fin 3 → X) (D : Fin 3 → Fin 3 → ℝ),
      (∀ i j, |D i j - dist (z i) (z j)| ≤ η * dist (z i) (z j)) →
      |estimate D - S.delta (Finset.univ.image z)| ≤ ε * S.delta (Finset.univ.image z)}

/-- The optimal relative error is attained by dividing the measured perimeter by the
midpoint of its two extremal rates. This is an original deduction. At `omega K = 9/4`,
the optimal error is `(1 + 17η) / (17 + η)`. Exact distances give error `1/17`. -/
theorem isLeast_trianglePriceErrors (K : Type) [Field K] {η : ℝ} (hη : 0 ≤ η) (hη1 : η < 1) :
    IsLeast (trianglePriceErrors K η)
      (((1 + η) * omega K - 2 * (1 - η)) / ((1 + η) * omega K + 2 * (1 - η))) := by
  have ha : 0 < 1 - η := sub_pos.mpr hη1
  have hb : 0 < 1 + η := by positivity
  have hω : 0 < omega K := by linarith [two_le_omega K]
  have hden : 0 < (1 + η) * omega K + 2 * (1 - η) := by positivity
  constructor
  · refine ⟨fun D => 2 * (D 0 2 + D 0 1 + D 1 2) / ((1 + η) * omega K + 2 * (1 - η)), ?_⟩
    intro X _ _ _ S z D hD
    have h₁ := abs_le.mp (hD 0 2)
    have h₂ := abs_le.mp (hD 0 1)
    have h₃ := abs_le.mp (hD 1 2)
    rw [abs_le]
    constructor
    · field_simp
      linarith only [h₁.1, h₂.1, h₃.1, mul_le_mul_of_nonneg_left
        (S.two_mul_delta_le_perimeter z) ha.le]
    · field_simp
      linarith only [h₁.2, h₂.2, h₃.2, mul_le_mul_of_nonneg_left
        (perimeter_le_omega_mul_delta S z) hb.le]
  · rintro ε ⟨estimate, good⟩
    obtain ⟨X, m, hX, e, S, z, Y, d, hY, f, T, w, hd, hS, hT⟩ :=
      extremal_triangles K (div_pos ha hb) ((div_le_one hb).mpr (by linarith))
    -- One observation underestimates every edge of the first triangle and
    -- overestimates every edge of the second.
    let D := fun i j => (1 - η) * dist (z i) (z j)
    have lo := good X m hX e S z D fun i j => by
      simp [D, sub_mul, abs_of_nonneg (mul_nonneg hη dist_nonneg)]
    have hi := good Y d hY f T w D fun i j => by
      have h : D i j = (1 + η) * dist (w i) (w j) := by
        rw [hd, ← mul_assoc, mul_div_cancel₀ _ hb.ne']
      rw [h, add_mul, one_mul, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hη dist_nonneg)]
    rw [hS, mul_one] at lo
    have h : 1 - ε ≤ (1 + ε) * T.delta (Finset.univ.image w) := by
      linarith only [(abs_le.mp lo).1, (abs_le.mp hi).2]
    rw [hT] at h
    rw [div_le_iff₀ hden]
    field_simp at h
    linarith only [h]

end Cslib.Circuits.Arithmetic.MatrixMultiplication
