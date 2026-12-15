/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.TriangleSupportDensity
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.TriangleWidth
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Uniform support estimates for spectral diagonals

The support function compares finite convex hulls by separation. A cube built from the
coordinate segments converts a uniform error on the sphere into a bound for the diagonal
price and the Gaussian mean width, independent of the number of vertices.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Mean width on Euclidean
  flats][OpenAI2026EuclideanSpectrum]
-/

public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace Pointwise

namespace Cslib.DiagonalRate

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

/-- Domination of support functions puts every vertex inside the larger convex hull. -/
theorem subset_convexHull_of_polytopeSupport_le {A B : Finset E} (hA : A.Nonempty)
    (hB : B.Nonempty) (h : ∀ g, polytopeSupport hA g ≤ polytopeSupport hB g) :
    (A : Set E) ⊆ convexHull ℝ (B : Set E) := by
  intro x hx
  by_contra hnot
  obtain ⟨f, t, ht, hx'⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((finite_toSet B).isCompact_convexHull ℝ).isClosed hnot
  let g := (InnerProductSpace.toDual ℝ E).symm f
  have hg (v : E) : ⟪v, g⟫ = f v := (real_inner_comm ..).trans InnerProductSpace.toDual_symm_apply
  have hsmall : polytopeSupport hB g ≤ t := sup'_le _ _ fun v hv =>
    (hg v).le.trans (ht v (subset_convexHull ℝ _ hv)).le
  have hbig : f x ≤ polytopeSupport hA g := (hg x).symm.le.trans (le_sup' (fun v => ⟪v, g⟫) hx)
  exact hx'.not_ge (hbig.trans ((h g).trans hsmall))

/-- Gaussian mean width is monotone in the support function. -/
theorem meanWidth_le_of_polytopeSupport_le {A B : Finset E} (hA : A.Nonempty)
    (hB : B.Nonempty) (h : ∀ g, polytopeSupport hA g ≤ polytopeSupport hB g) :
    meanWidth A ≤ meanWidth B := by
  simp only [meanWidth, dite_eq_left hA, dite_eq_left hB]
  exact mul_le_mul_of_nonneg_left (integral_mono (integrable_support hA) (integrable_support hB) h)
    (sqrt_nonneg _)

private theorem triangleSum_nonempty {ι : Type*} (F : Finset ι) (a b c : ι → E) :
    (∑ i ∈ F, ({a i, b i, c i} : Finset E)).Nonempty := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp [← singleton_zero]⟩
  | insert i F hi ih => rw [sum_insert hi]; exact (insert_nonempty ..).add ih

private theorem polytopeSupport_sum_triangles {ι : Type*} (F : Finset ι) (a b c : ι → E) (g : E) :
    polytopeSupport (triangleSum_nonempty F a b c) g =
      ∑ i ∈ F, max ⟪a i, g⟫ (max ⟪b i, g⟫ ⟪c i, g⟫) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [polytopeSupport, ← singleton_zero]
  | insert i F hi ih =>
    simp only [sum_insert hi]
    rw [polytopeSupport_add (insert_nonempty ..) (triangleSum_nonempty F a b c), ih]
    simp [polytopeSupport, sup'_insert]

private theorem meanWidth_sum_triangles {ι : Type*} (F : Finset ι) (a b c : ι → E) :
    meanWidth (∑ i ∈ F, {a i, b i, c i}) =
      ∑ i ∈ F, (dist (a i) (b i) + dist (b i) (c i) + dist (c i) (a i)) / 2 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have hzero := meanWidth_triple (0 : E) 0 0
    simpa [← singleton_zero] using hzero
  | insert i F hi ih =>
    rw [sum_insert hi, sum_insert hi, meanWidth_add (insert_nonempty ..)
      (triangleSum_nonempty F a b c), meanWidth_triple, ih]

private theorem polytopeSupport_smul {A : Finset E} (hA : A.Nonempty) (g : E) {r : ℝ}
    (hr : 0 ≤ r) : polytopeSupport hA (r • g) = r * polytopeSupport hA g := by
  simp only [polytopeSupport, real_inner_smul_right, mul₀_sup' hr]

private theorem polytopeSupport_le_of_unit {A B : Finset E} (hA : A.Nonempty) (hB : B.Nonempty)
    {ε : ℝ} (h : ∀ g : E, ‖g‖ = 1 → polytopeSupport hA g ≤ polytopeSupport hB g + ε)
    (g : E) : polytopeSupport hA g ≤ polytopeSupport hB g + ε * ‖g‖ := by
  by_cases hz : g = 0
  · simp [hz, polytopeSupport]
  let u := ‖g‖⁻¹ • g
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hz
  have hg : ‖g‖ • u = g := smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) g
  have hh := mul_le_mul_of_nonneg_left (h u hu) (norm_nonneg g)
  rwa [mul_add, ← polytopeSupport_smul hA u (norm_nonneg g),
    ← polytopeSupport_smul hB u (norm_nonneg g), hg, mul_comm ‖g‖] at hh

end Cslib.DiagonalRate

namespace Cslib.PartyTensor.SpectralSpace

open SubspaceExpr Cslib.DiagonalRate

variable {K Y : Type} [Field K] [Infinite K] [PseudoMetricSpace Y] [DecidableEq Y]
  (S : SpectralSpace K Y) {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

/-- Uniform support error on the unit sphere bounds both diagonal-price and Gaussian-width
errors by the width of a coordinate cube of radius `ε`. The factor depends only on dimension. -/
theorem abs_sub_le_of_uniform_polytopeSupport (e : E → Y) (he : Isometry e)
    (hadd : ∀ {A B : Finset E}, A.Nonempty → B.Nonempty →
      S.delta ((A + B).image e) ≤ S.delta (A.image e) + S.delta (B.image e))
    {A B : Finset E} (hA : A.Nonempty) (hB : B.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ g : E, ‖g‖ = 1 → |polytopeSupport hA g - polytopeSupport hB g| ≤ ε) :
    |S.delta (A.image e) - S.delta (B.image e)| ≤ 2 * k * ε ∧
      |meanWidth A - meanWidth B| ≤ 2 * k * ε := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let w (i : Fin k) := ε • b i
  let Q := ∑ i, ({-(w i), w i, w i} : Finset E)
  have hQ : Q.Nonempty := triangleSum_nonempty univ (fun i => -w i) w w
  have hs (g : E) : ε * ‖g‖ ≤ polytopeSupport hQ g := by
    have hnorm := norm_sum_le (univ : Finset (Fin k)) (fun i => ⟪b i, g⟫ • b i)
    rw [b.sum_repr'] at hnorm
    simp only [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs] at hnorm
    have hh := mul_le_mul_of_nonneg_left hnorm hε
    rw [mul_sum] at hh
    refine hh.trans_eq ?_
    rw [polytopeSupport_sum_triangles]
    apply sum_congr rfl
    intro i _
    simp only [w, inner_neg_left, real_inner_smul_left, max_self]
    rw [max_comm, ← abs_eq_max_neg, abs_mul, abs_of_nonneg hε]
  have hw : meanWidth Q = 2 * k * ε := by
    rw [meanWidth_sum_triangles]
    have hd (i : Fin k) : dist (-w i) (w i) = 2 * ε := by
      rw [dist_eq_norm, show -w i - w i = -(w i + w i) by abel, norm_neg, ← two_smul ℝ,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      simp [w, norm_smul, b.norm_eq_one, abs_of_nonneg hε]
    simp only [dist_self, dist_comm (w _) (-w _), hd, add_zero]
    simp
    ring
  have hpad {U V : Finset E} (hU : U.Nonempty) (hV : V.Nonempty)
      (hv : ∀ g : E, ‖g‖ = 1 → polytopeSupport hU g ≤ polytopeSupport hV g + ε) :
      S.delta (U.image e) ≤ S.delta (V.image e) + 2 * k * ε ∧
        meanWidth U ≤ meanWidth V + 2 * k * ε := by
    have hcomp (g : E) : polytopeSupport hU g ≤ polytopeSupport (hV.add hQ) g := by
      rw [polytopeSupport_add hV hQ]
      exact (polytopeSupport_le_of_unit hU hV hv g).trans (add_le_add_right (hs g) _)
    have hp := S.delta_image_le_of_subset_convexHull e he (hV.add hQ)
      (subset_convexHull_of_polytopeSupport_le hU (hV.add hQ) hcomp)
    have hm := meanWidth_le_of_polytopeSupport_le hU (hV.add hQ) hcomp
    rw [S.delta_image_add_sum_triangles e he hadd univ (fun i => -w i) w w hV, hw] at hp
    rw [meanWidth_add hV hQ, hw] at hm
    exact ⟨hp, hm⟩
  have hab := hpad hA hB fun g hg => by linarith [(abs_le.mp (h g hg)).2]
  have hba := hpad hB hA fun g hg => by linarith [(abs_le.mp (h g hg)).1]
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith [hab.1, hab.2, hba.1, hba.2]

/-- For a finite polytope on a homogeneous convex spectral flat, uniform approximation of its
support by signed linear combinations of triangle supports identifies its diagonal rate. -/
theorem delta_eq_meanWidth_of_triangle_approximation (e : E → Y) (he : Isometry e)
    (C : SiteCone Y) (hhom : S.HasHomogeneousPrice C) (hconv : S.HasConvexPrice C)
    (hdouble : ∀ x, C.dil 2 (e x) = e ((2 : ℝ) • x))
    (hmid : ∀ x y, C.geo (e x) (e y) (1 / 2) = e ((1 / 2 : ℝ) • (x + y)))
    {V : Finset E} (hV : V.Nonempty)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (t : Fin n → ℝ) (a b c : Fin n → E),
      ∀ g : E, ‖g‖ = 1 → |polytopeSupport hV g -
        ∑ i, t i * max ⟪a i, g⟫ (max ⟪b i, g⟫ ⟪c i, g⟫)| ≤ ε) :
    S.delta (V.image e) = meanWidth V := by
  have hadd {A B : Finset E} := S.delta_image_add_le e C hhom hconv hdouble hmid (A := A) (B := B)
  have hbound (ε : ℝ) (hε : 0 < ε) : |S.delta (V.image e) - meanWidth V| ≤ 4 * k * ε := by
    obtain ⟨n, t, a, b, c, h⟩ := happrox ε hε
    let pos (i : Fin n) := max (t i) 0
    let neg (i : Fin n) := max (-t i) 0
    let P (s : Fin n → ℝ) := ∑ i, ({s i • a i, s i • b i, s i • c i} : Finset E)
    have hn (s) : (P s).Nonempty := triangleSum_nonempty univ _ _ _
    have hs (s : Fin n → ℝ) (hpos : ∀ i, 0 ≤ s i) (g : E) :
        polytopeSupport (hn s) g = ∑ i, s i * max ⟪a i, g⟫ (max ⟪b i, g⟫ ⟪c i, g⟫) := by
      rw [polytopeSupport_sum_triangles]
      simp only [real_inner_smul_left, mul_max_of_nonneg _ _ (hpos _)]
    have hdiff (g : E) : polytopeSupport (hn pos) g - polytopeSupport (hn neg) g =
        ∑ i, t i * max ⟪a i, g⟫ (max ⟪b i, g⟫ ⟪c i, g⟫) := by
      rw [hs pos (fun _ => le_max_right ..), hs neg (fun _ => le_max_right ..), ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sub_mul]
      congr 1
      simp only [pos, neg]
      grind
    have hclose (g : E) (hg : ‖g‖ = 1) :
        |polytopeSupport (hV.add (hn neg)) g - polytopeSupport (hn pos) g| ≤ ε := by
      have hh := h g hg
      rw [← hdiff g] at hh
      rwa [polytopeSupport_add hV (hn neg), add_sub_assoc, ← neg_sub, ← sub_eq_add_neg]
    obtain ⟨hp, hw⟩ := S.abs_sub_le_of_uniform_polytopeSupport e he hadd
      (hV.add (hn neg)) (hn pos) hε.le hclose
    have hpadd (s) {U : Finset E} (hU : U.Nonempty) : S.delta ((U + P s).image e) =
        S.delta (U.image e) + meanWidth (P s) :=
      S.delta_image_add_sum_triangles e he hadd univ _ _ _ hU
    have hzero : S.delta {e 0} = 0 := by
      rw [← insert_eq_of_mem (mem_singleton_self (e 0)), S.delta_pair, dist_self]
    have hpp := hpadd pos (singleton_nonempty (0 : E))
    rw [singleton_zero, zero_add] at hpp
    rw [show (0 : Finset E).image e = {e 0} from image_singleton .., hzero, zero_add] at hpp
    rw [hpadd neg hV, hpp] at hp
    rw [meanWidth_add hV (hn neg)] at hw
    apply abs_le.mpr
    obtain ⟨hp₁, hp₂⟩ := abs_le.mp hp
    obtain ⟨hw₁, hw₂⟩ := abs_le.mp hw
    constructor <;> linarith
  by_contra hne
  let d := |S.delta (V.image e) - meanWidth V|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hk : 0 < 4 * (k : ℝ) + 1 := by positivity
  have hh := hbound (d / (4 * k + 1)) (div_pos hd hk)
  change d ≤ _ at hh
  rw [← mul_div_assoc, le_div_iff₀ hk] at hh
  nlinarith

/-- The diagonal rate on every finite polytope in a homogeneous convex Euclidean flat is
its normalized Gaussian mean width. The cone placement preserves coordinate midpoints
and doubling in the flat. -/
theorem delta_eq_meanWidth_of_homogeneous_flat (e : E → Y) (he : Isometry e)
    (C : SiteCone Y) (hhom : S.HasHomogeneousPrice C) (hconv : S.HasConvexPrice C)
    (hdouble : ∀ x, C.dil 2 (e x) = e ((2 : ℝ) • x))
    (hmid : ∀ x y, C.geo (e x) (e y) (1 / 2) = e ((1 / 2 : ℝ) • (x + y)))
    {V : Finset E} (hV : V.Nonempty) : S.delta (V.image e) = meanWidth V := by
  apply S.delta_eq_meanWidth_of_triangle_approximation e he C hhom hconv hdouble hmid hV
  intro ε hε
  let f : C(Metric.sphere (0 : E) 1, ℝ) := ⟨fun u => polytopeSupport hV u, by
    apply Continuous.finset_sup'_apply hV
    intro i _
    fun_prop⟩
  obtain ⟨n, t, a, b, c, h⟩ := TriangleSupport.exists_sum_triangles_approx f hε
  exact ⟨n, t, a, b, c, fun g hg => (h ⟨g, mem_sphere_zero_iff_norm.mpr hg⟩).le⟩

end Cslib.PartyTensor.SpectralSpace
