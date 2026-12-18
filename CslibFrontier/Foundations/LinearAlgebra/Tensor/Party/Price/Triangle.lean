/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.DimensionBound
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.TriangleDiagonal
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# Three-site diagonal prices

The triangle restriction in [OpenAI2026EuclideanSpectrum, §5.1, pp. 24–25] gives a common label of
dimension `m * rothNumberNat m` from three wires of dimension `3 * m`. Behrend's bound gives
the factor of two between the diagonal exponent and the sum of the wire exponents.
This bound applies even when placements coincide.

For the reverse construction we recover the inclusion of the perimeter-two face
of [Strassen1988] by combining slice rank with localization. We follow the formulation in
[VranaZuiddam2026, §4.7, Theorem 4.8, pp. 34–35], where the three binary wires are the three
rectangular products with one index of size two and the other indices of size one.
We only need the inclusion of the face, without the stronger star-convexity conclusion.
-/

namespace Cslib.PartyTensor

open Real

/-- The Behrend loss is of order `√(log m)`, even after multiplying the dimension by `m`.
Comparing a linear function of `log m` to this error gives the required asymptotic factor. -/
private theorem two_mul_le_of_roth {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ m : ℕ, 0 < m →
      x * log ↑(m * rothNumberNat m) ≤ y * log ↑(3 * m)) :
    2 * x ≤ y := by
  by_contra! hxy
  let d := 2 * x - y
  have hd : 0 < d := sub_pos.mpr hxy
  let s := max 1 ((4 * x + y * log 3) / d)
  have hs : 1 ≤ s := le_max_left _ _
  obtain ⟨m, hm⟩ := exists_nat_gt (exp (s ^ 2))
  have hmR : 0 < (m : ℝ) := (exp_pos _).trans hm
  have hmN : 0 < m := by exact_mod_cast hmR
  have hlog : s ^ 2 < log (m : ℝ) := by
    simpa only [log_exp] using log_lt_log (exp_pos _) hm
  have hlog₀ : 0 ≤ log (m : ℝ) := (sq_nonneg s).trans hlog.le
  let w := √(log (m : ℝ))
  have hsw : s < w := Real.lt_sqrt_of_sq_lt hlog
  have hw : 1 < w := hs.trans_lt hsw
  have hlarge : 4 * x + y * log 3 < w * d :=
    (div_lt_iff₀ hd).1 ((le_max_right _ _).trans_lt hsw)
  have hbase := log_le_log (mul_pos hmR (exp_pos _)) (Behrend.roth_lower_bound (N := m))
  have hroth : 0 < (rothNumberNat m : ℝ) :=
    (mul_pos hmR (exp_pos _)).trans_le (Behrend.roth_lower_bound (N := m))
  rw [log_mul hmR.ne' (exp_ne_zero _), log_exp] at hbase
  have hbound := h m hmN
  push_cast at hbound
  rw [log_mul hmR.ne' hroth.ne', log_mul (by norm_num) hmR.ne'] at hbound
  have hmain : x * (2 * log (m : ℝ) - 4 * w) ≤ y * (log 3 + log (m : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left ?_ hx).trans hbound
    linarith only [hbase]
  have herr : y * log 3 ≤ y * log 3 * w :=
    le_mul_of_one_le_right (mul_nonneg hy (log_nonneg (by norm_num))) hw.le
  have hcut : 4 * x * w + y * log 3 < d * w ^ 2 := by
    have hscaled := mul_lt_mul_of_pos_right hlarge (lt_trans zero_lt_one hw)
    nlinarith only [hscaled, herr]
  have hsquare : w ^ 2 = log (m : ℝ) := sq_sqrt hlog₀
  rw [hsquare] at hcut
  dsimp only [d] at hcut
  linarith only [hcut, hmain]

namespace SpectralPoint

variable {K : Type*} {I : Type} [CommSemiring K] [Fintype I] [DecidableEq I] (F : SpectralPoint K I)

/-- The shared-label exponent at three parties is at most half the sum of the wire exponents. -/
public theorem two_mul_unitExponent_le_perimeter (a b c : I) :
    2 * F.unitExponent ![a, b, c] ≤
      F.wireExponent a b + F.wireExponent b c + F.wireExponent c a := by
  let _ : Nonempty I := ⟨a⟩
  apply two_mul_le_of_roth (F.unitExponent_nonneg _)
    (by positivity [F.wireExponent_nonneg a b, F.wireExponent_nonneg b c,
      F.wireExponent_nonneg c a])
  intro m hm
  let G := F.pull ![a, b, c]
  have hroth : 0 < (rothNumberNat m : ℝ) :=
    (mul_pos (by exact_mod_cast hm) (exp_pos _)).trans_le (Behrend.roth_lower_bound (N := m))
  have hq : 0 < m * rothNumberNat m := Nat.mul_pos hm (by exact_mod_cast hroth)
  have hn : 1 ≤ 3 * m := by lia
  have H := G.monotone (unit_le_triangle_rothNumberNat K m)
  rw [G.apply_matrixWires hn hn hn,
    ← G.congr (antisymmRel_push_id (unit K (Fin 3) (m * rothNumberNat m))),
    G.apply_push_unit id hq] at H
  have hd : 0 < ((3 * m : ℕ) : ℝ) := by exact_mod_cast hn
  have hqR : 0 < ((m * rothNumberNat m : ℕ) : ℝ) := by exact_mod_cast hq
  have hmul := log_le_log (Real.rpow_pos_of_pos hqR _) H
  simp only [← Real.rpow_add hd, Real.log_rpow hqR, Real.log_rpow hd, G,
    pull_unitExponent, Function.comp_id, pull_wireExponent, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at hmul
  change _ ≤ (F.wireExponent a c + F.wireExponent a b + F.wireExponent b c) * _ at hmul
  simpa only [F.wireExponent_comm a c, add_rotate] using hmul

/-- The shared-bit price of three parties with a normalized diagonal forces a perimeter
of at least two. -/
private theorem two_le_perimeter {L : Type*} [Field L] (G : SpectralPoint L (Fin 3))
    (h : G (unit L (Fin 3) 2) = 2) :
    2 ≤ G.wireExponent 0 2 + G.wireExponent 0 1 + G.wireExponent 1 2 := by
  have hid : (![0, 1, 2] : Fin 3 → Fin 3) = id := by
    funext i
    fin_cases i <;> rfl
  have hu := G.two_mul_unitExponent_le_perimeter 0 1 2
  rw [hid, unitExponent, G.congr (antisymmRel_push_id _), h, Real.logb_self_eq_one
    (by norm_num), mul_one, G.wireExponent_comm 2 0] at hu
  linarith

/-- A point below the weighted dimension bound charges at most the sum of the weights
at the two ends. The fiber computation counts both legs even for a loop. -/
private theorem wire_le_weights {L : Type*} [Field L] (G : SpectralPoint L (Fin 3))
    (θ : Fin 3 → ℝ) (hle : ∀ t : PartyTensor L (Fin 3),
      G t ≤ ∏ i, (Fintype.card (t.Index i) : ℝ) ^ θ i) (a b : Fin 3) :
    G.wireExponent a b ≤ θ a + θ b := by
  let ends : Fin 2 → Fin 3 := ![a, b]
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp
  rw [← G.apply_wire_two]
  refine (hle _).trans_eq ?_
  have hsum : ∑ i, (Fintype.card {j // ends j = i} : ℝ) * θ i = θ a + θ b := by
    calc
      _ = ∑ i, ∑ j : {j // ends j = i}, θ (ends j.val) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun j _ => congrArg θ j.property.symm
      _ = ∑ j, θ (ends j) := Fintype.sum_fiberwise ends (fun j => θ (ends j))
      _ = _ := Fin.sum_univ_two _
  rw [← hsum, Real.rpow_sum_of_pos (by norm_num)]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (Fintype.card ({j // ends j = i} → Fin 2) : ℝ) ^ θ i = _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.rpow_natCast_mul (by norm_num)]

/-- Any perimeter-two triangle with sides at most one occurs at unit shared-bit price.
We realize Strassen's perimeter-two face by the diagonal slice bound and localization.
The sides are given in order 02, 01, 12. -/
public theorem exists_of_perimeter_two (L : Type*) [Field L] {x y z : ℝ}
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) (hp : x + y + z = 2) :
    ∃ G : SpectralPoint L (Fin 3), (∀ n, G (unit L (Fin 3) n) = n) ∧
      G.wireExponent 0 2 = x ∧ G.wireExponent 0 1 = y ∧ G.wireExponent 1 2 = z := by
  let θ := ![1 - z, 1 - x, 1 - y]
  have hθ (i : Fin 3) : 0 ≤ θ i := by
    fin_cases i <;> simp [θ, sub_nonneg, hx, hy, hz]
  have hs : ∑ i, θ i = 1 := by
    rw [Fin.sum_univ_three]
    change 1 - z + (1 - x) + (1 - y) = 1
    linarith
  obtain ⟨G, hle, hu⟩ := exists_le_dimension L (by decide : 2 ≤ 3) θ hθ hs
  have hu2 : G (unit L (Fin 3) 2) = 2 := by simpa using hu 2
  have h02 : G.wireExponent 0 2 ≤ 1 - z + (1 - y) := wire_le_weights G θ hle 0 2
  have h01 : G.wireExponent 0 1 ≤ 1 - z + (1 - x) := wire_le_weights G θ hle 0 1
  have h12 : G.wireExponent 1 2 ≤ 1 - x + (1 - y) := wire_le_weights G θ hle 1 2
  have h := two_le_perimeter G hu2
  exact ⟨G, hu, by linarith, by linarith, by linarith⟩

end SpectralPoint

/-- In any compatible spectral space the rate of a bit shared by three sites is at most
the semiperimeter, including when sites coincide. -/
public theorem SpectralSpace.two_mul_delta_le_perimeter {K X : Type*} [Field K]
    [PseudoMetricSpace X] [DecidableEq X] (S : SpectralSpace K X) (z : Fin 3 → X) :
    2 * S.delta (Finset.univ.image z) ≤
      dist (z 0) (z 2) + dist (z 0) (z 1) + dist (z 1) (z 2) := by
  rcases (S.delta_nonneg (Finset.univ.image z)).eq_or_lt with h | h
  · rw [← h, mul_zero]
    positivity
  have hn : S.point z (unit K (Fin 3) 2) = 2 := by simpa using S.point_unit z h 2 (by decide)
  have hw := S.toPricedSpace_hasExactWirePrices.wire_eq_dist z
  rw [← hw, ← hw, ← hw, ← mul_add, ← mul_add, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (SpectralPoint.two_le_perimeter (S.point z) hn) h.le

end Cslib.PartyTensor
