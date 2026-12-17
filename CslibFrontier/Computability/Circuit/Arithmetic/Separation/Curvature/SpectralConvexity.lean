/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.ConeHomogenization
public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.OfWirePrice
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.Curvature
import CslibFrontier.Foundations.Geometry.CAT0.Toolkit
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Random

/-!
# Joint geodesic convexity of native tensor prices

Adjoin a party for every moving leg and extend the spectral point by a common random choice
of endpoints. The extension retains the tensor at its old placement and the old wire metric.
Each new party lies at the prescribed fraction of its interval. The CAT(0) realization of
the extended wire metric identifies it with the corresponding old interval point, allowing
transport between the two placements with zero wire cost.

## References

* [Anthropic, *VP ≠ VNP over every field*, Propositions A.7 and C.3][AnthropicVPVNP2026]
* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Joint convexity of
  placement][OpenAI2026EuclideanSpectrum]
-/

public section

namespace Cslib.PartyTensor

open Finset

variable {K : Type} [Field K]

/-- Move every leg to the same fraction of its wire interval. A common random endpoint
choice bounds the tensor price by the corresponding weighted sum of the endpoint prices. -/
theorem SpectralPoint.log_push_le_of_interval {J I : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype I] [DecidableEq I] (F : SpectralPoint K J) (a b m : I → J) (T : PartyTensor K I)
    {y : ∀ i, T.Index i} (hy : T.entry y ≠ 0) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : ∀ i, F.wireExponent (a i) (m i) = r * F.wireExponent (a i) (b i))
    (hb : ∀ i, F.wireExponent (m i) (b i) = (1 - r) * F.wireExponent (a i) (b i)) :
    Real.log (F (push m T)) ≤
      (1 - r) * Real.log (F (push a T)) + r * Real.log (F (push b T)) := by
  let R : Fin 2 → ℝ := ![1 - r, r]
  let σ : Fin 2 → I → J := ![a, b]
  have hR (l : Fin 2) : 0 ≤ R l := by fin_cases l <;> simp [R, hr, hr']
  have hpos (p : I → J) : 0 < F (push p T) :=
    zero_lt_one.trans_le (F.toUpperFunctional.one_le (push_entry_ne_zero p hy))
  obtain ⟨G, hG, hwire, hkeep⟩ := F.exists_extend_keep R hR
    (by simp [R, Fin.sum_univ_two]) σ
  obtain ⟨X, _, _, f, _, hf⟩ :=
    Circuits.Arithmetic.Separation.Curvature.exists_completeCAT0Space_of_isPrice
      (isPrice_wireExponent G)
  have hdist (p q : J) : dist (f (Sum.inl p)) (f (Sum.inl q)) = F.wireExponent p q := by
    rw [hf, ← G.pull_wireExponent, hkeep]
  have hzero (i : I) : G.wireExponent (Sum.inl (m i)) (Sum.inr i) = 0 := by
    have h₁ := hwire (Sum.inl (a i)) (Sum.inr i)
    have h₂ := hwire (Sum.inr i) (Sum.inl (b i))
    simp only [R, σ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Sum.elim_inl, Sum.elim_inr, id_eq, F.wireExponent_self, mul_zero, zero_add, add_zero] at h₁ h₂
    rw [← hf] at h₁ h₂
    have htri := dist_triangle (f (Sum.inl (a i))) (f (Sum.inr i)) (f (Sum.inl (b i)))
    rw [hdist] at htri
    have hu := CAT0.existsUnique_dist_eq (f (Sum.inl (a i))) (f (Sum.inl (b i))) hr hr'
    have he := hu.unique (y₁ := f (Sum.inl (m i))) (y₂ := f (Sum.inr i))
      ⟨by rw [hdist, hdist, ha], by rw [hdist, hdist, hb]⟩
      ⟨by rw [hdist]; linarith, by rw [hdist]; linarith⟩
    rw [← hf, he, dist_self]
  have hmove := G.apply_push_le (Sum.inl ∘ m) Sum.inr T
  simp only [Function.comp_apply, hzero, Real.rpow_zero, prod_const_one, one_mul] at hmove
  have hkeepT : G (push (Sum.inl ∘ m) T) = F (push m T) :=
    (G.congr (antisymmRel_push_push Sum.inl m T)).symm.trans (by rw [← G.pull_apply, hkeep])
  rw [hkeepT] at hmove
  have hnew := hG (push Sum.inr T)
  have hcomp (q : I → J) : F (push (Sum.elim id q) (push Sum.inr T)) = F (push q T) :=
    F.congr (antisymmRel_push_push _ _ _)
  simp only [Fin.prod_univ_two, R, σ, Matrix.cons_val_zero, Matrix.cons_val_one, hcomp] at hnew
  have hlog := Real.log_le_log (hpos m) (hmove.trans hnew)
  rwa [Real.log_mul (Real.rpow_pos_of_pos (hpos a) _).ne' (Real.rpow_pos_of_pos (hpos b) _).ne',
    Real.log_rpow (hpos a), Real.log_rpow (hpos b)] at hlog

namespace SpectralSpace

variable {X : Type} [MetricSpace X] [DecidableEq X] (S : SpectralSpace K X)
  (P : SubspaceExpr.SiteCone X)

/-- Tensor prices on a native spectral space are jointly convex along simultaneous CAT(0)
geodesics. The existing interval points are characterized by their distances to the endpoints. -/
theorem hasConvexPrice_of_isPointAt
    (hg : ∀ x y : X, ∀ r ∈ Set.Icc (0 : ℝ) 1, CAT0.IsPointAt x y r (P.geo x y r)) :
    S.HasConvexPrice P := by
  intro I _ _ x y T v hv r hr hr'
  let m (i : I) := P.geo (x i) (y i) r
  rcases isEmpty_or_nonempty I with hI | hI
  · have h (z : I → X) : S.toPricedSpace.price z T = 0 := by
      exact S.price_isEmpty z T
    rw [h, h, h]; simp
  let z (p : Fin 3 × I) := ![x, y, m] p.1 p.2
  let F := S.point z
  let c := S.delta (univ.image z)
  let a (i : I) := ((0 : Fin 3), i)
  let b (i : I) := ((1 : Fin 3), i)
  let u (i : I) := ((2 : Fin 3), i)
  have hp (p : I → Fin 3 × I) :
      c * Real.log (F (push p T)) = S.toPricedSpace.price (z ∘ p) T :=
    S.price_push z p T v hv
  change S.toPricedSpace.price (z ∘ u) T ≤
    (1 - r) * S.toPricedSpace.price (z ∘ a) T + r * S.toPricedSpace.price (z ∘ b) T
  rw [← hp, ← hp, ← hp]
  rcases (S.delta_nonneg (univ.image z)).eq_or_lt with hd | hpos
  · change 0 = c at hd
    rw [← hd]; simp
  change 0 < c at hpos
  have hw (p q : Fin 3 × I) : c * F.wireExponent p q = dist (z p) (z q) :=
    S.toPricedSpace_hasExactWirePrices.wire_eq_dist z p q
  have h := F.log_push_le_of_interval a b u T hv hr hr' (fun i => ?_) (fun i => ?_)
  · simpa only [mul_add, mul_left_comm c] using mul_le_mul_of_nonneg_left h hpos.le
  · apply (mul_right_inj' hpos.ne').mp
    rw [hw, mul_left_comm c r, hw]
    exact (hg _ _ r ⟨hr, hr'⟩).dist_left hr hr'
  · apply (mul_right_inj' hpos.ne').mp
    rw [hw, mul_left_comm c (1 - r), hw]
    exact (hg _ _ r ⟨hr, hr'⟩).dist_right hr hr'

include S in
/-- Every native spectral system on a metric cone selects a homogeneous and jointly
geodesically convex system with the same wire metric. -/
theorem exists_homogeneous_convex
    (hd : ∀ h : ℝ, 0 < h → ∀ x y : X, dist (P.dil h x) (P.dil h y) = h * dist x y)
    (hg : ∀ x y : X, ∀ r ∈ Set.Icc (0 : ℝ) 1, CAT0.IsPointAt x y r (P.geo x y r)) :
    ∃ Q : SpectralSpace K X, Q.HasHomogeneousPrice P ∧ Q.HasConvexPrice P := by
  refine S.exists_homogeneous_of_geodesicConvexPrice P (S.hasConvexPrice_of_isPointAt P hg) hd
    fun h hh x y r hr => ?_
  apply (hg _ _ r hr).eq_of_dist
  · rw [hd h hh, hd h hh, (hg x y r hr).dist_left hr.1 hr.2]; ring
  · rw [hd h hh, hd h hh, (hg x y r hr).dist_right hr.1 hr.2]; ring

/-- A tensor wire-price metric on a CAT(0) cone admits homogeneous and jointly convex
spectral prices over the same field. -/
theorem exists_homogeneous_convex_of_isPrice (h : IsPrice K (dist : X → X → ℝ))
    (hd : ∀ t : ℝ, 0 < t → ∀ x y : X, dist (P.dil t x) (P.dil t y) = t * dist x y)
    (hg : ∀ x y : X, ∀ t ∈ Set.Icc (0 : ℝ) 1, CAT0.IsPointAt x y t (P.geo x y t)) :
    ∃ Q : SpectralSpace K X, Q.HasHomogeneousPrice P ∧ Q.HasConvexPrice P := by
  obtain ⟨S⟩ := nonempty_iff_isPrice.mpr h
  exact S.exists_homogeneous_convex P hd hg

end SpectralSpace

end Cslib.PartyTensor
