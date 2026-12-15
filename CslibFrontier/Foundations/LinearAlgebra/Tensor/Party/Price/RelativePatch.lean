/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.TangentFlat
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.PatchTransfer
public import Mathlib.Analysis.Convex.Intrinsic

/-!
# Spectral diagonal prices on relative Euclidean patches

Gaussian projection preserves the mean width under affine isometric embeddings. Taking
coordinates in the affine span of the vertices permits the tangent calculation around a
relative interior point, even for lower-dimensional configurations.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Euclidean patch
  rates][OpenAI2026EuclideanSpectrum]
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Pointwise

namespace Cslib.DiagonalRate

variable {k m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- Orthogonal projection to the coordinates of an isometrically embedded flat sends the
ambient standard Gaussian to the intrinsic standard Gaussian. -/
theorem stdGaussian_map_adjoint_linearIsometry (L : E →ₗᵢ[ℝ] F) :
    (stdGaussian F).map (L.toContinuousLinearMap.adjoint) = stdGaussian E := by
  apply Measure.ext_of_charFun
  ext t
  calc
    _ = charFun (stdGaussian F) (L t) := by
      rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply]
      simp only [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]
    _ = _ := by simp [charFun_stdGaussian]

/-- Linear isometric embeddings preserve mean width, including across different dimensions. -/
theorem meanWidth_image_linearIsometry (L : E →ₗᵢ[ℝ] F) {A : Finset E} (hA : A.Nonempty) :
    meanWidth (A.image L) = meanWidth A := by
  let P := L.toContinuousLinearMap.adjoint
  have hm : (stdGaussian F).map P = stdGaussian E := stdGaussian_map_adjoint_linearIsometry L
  have h := integral_map (μ := stdGaussian F) (φ := P) (f := polytopeSupport hA)
    P.continuous.aemeasurable (by rw [hm]; exact (integrable_support hA).aestronglyMeasurable)
  rw [hm] at h
  rw [meanWidth, dite_eq_left (hA.image _), meanWidth, dite_eq_left hA]
  congr 1
  convert! h.symm using 1
  congr 1
  funext g
  simp [P, polytopeSupport, sup'_image, ContinuousLinearMap.adjoint_inner_right]

/-- Ambient translations leave the mean width of a finite configuration unchanged. -/
theorem meanWidth_image_add_const {A : Finset E} (hA : A.Nonempty) (p : E) :
    meanWidth (A.image (fun x => x + p)) = meanWidth A := by
  have hs : meanWidth {p} = 0 := by simpa using meanWidth_triple p p p
  have heq : A.image (fun x => x + p) = A + {p} := by
    ext x
    simp only [mem_image, Finset.mem_add, mem_singleton]
    aesop
  rw [heq, meanWidth_add hA (singleton_nonempty p), hs, add_zero]

/-- An affine isometric embedding preserves mean width in its target ambient space. -/
theorem meanWidth_image_affineIsometry (f : E →ᵃⁱ[ℝ] F) {A : Finset E} (hA : A.Nonempty) :
    meanWidth (A.image f) = meanWidth A := by
  have hf (x : E) : f.linearIsometry x + f 0 = f x := by
    simpa using (f.map_vadd (0 : E) x).symm
  have heq : A.image f = (A.image f.linearIsometry).image (fun x => x + f 0) := by
    rw [image_image]
    exact image_congr fun x _ => (hf x).symm
  rw [heq, meanWidth_image_add_const (hA.image _), meanWidth_image_linearIsometry _ hA]

/-- Adding a point in the convex hull does not change Gaussian mean width. -/
theorem meanWidth_insert_of_mem_convexHull {A : Finset E} (hA : A.Nonempty) {x : E}
    (hx : x ∈ convexHull ℝ (A : Set E)) : meanWidth (insert x A) = meanWidth A := by
  have heq (g : E) : polytopeSupport (insert_nonempty x A) g = polytopeSupport hA g := by
    have hc : Convex ℝ {v : E | ⟪v, g⟫ ≤ polytopeSupport hA g} := by
      simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_comm g] using
        convex_halfSpace_le (innerSL ℝ g).toLinearMap.isLinear (polytopeSupport hA g)
    have hs : ∀ v ∈ A, ⟪v, g⟫ ≤ polytopeSupport hA g := fun v hv =>
      le_sup' (fun z => ⟪z, g⟫) hv
    have hh : ⟪x, g⟫ ≤ polytopeSupport hA g := convexHull_min (fun v hv => hs v hv) hc hx
    simpa only [polytopeSupport, sup'_insert hA] using max_eq_right hh
  exact le_antisymm (meanWidth_le_of_polytopeSupport_le (insert_nonempty ..) hA fun g => (heq g).le)
    (meanWidth_le_of_polytopeSupport_le hA (insert_nonempty ..) fun g => (heq g).ge)

end Cslib.DiagonalRate

namespace Cslib.PartyTensor.SpectralSpace

open Cslib.DiagonalRate

variable {K Y : Type} [Field K] [Infinite K] [PseudoMetricSpace Y] [DecidableEq Y]
  (S : SpectralSpace K Y) {k : ℕ}

omit [Infinite K] in
/-- Joint convexity of the prices pulls back through affine changes of coordinates. -/
theorem HasAffineConvexPriceOn.comp_affine {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : SpectralSpace K Y} {C : Set E} {e : E → Y}
    (hc : S.HasAffineConvexPriceOn e C) (f : F →ᵃ[ℝ] E) :
    S.HasAffineConvexPriceOn (e ∘ f) (f ⁻¹' C) := by
  intro I _ _ z w hz hw T y hy r hr
  have hh (i : I) := f.apply_lineMap (z i) (w i) r
  simpa only [Function.comp_def, ← AffineMap.lineMap_apply_module, hh] using
    hc (f ∘ z) (f ∘ w) hz hw T y hy r hr

local notation "E" => EuclideanSpace ℝ (Fin k)

private theorem delta_eq_meanWidth_of_centered_interior {C : Set E} (hC : Convex ℝ C)
    (e : E → Y) (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    (hc : S.HasAffineConvexPriceOn e C) (hO : (0 : E) ∈ interior C)
    {V : Finset E} (h0 : 0 ∈ V) (hVC : (V : Set E) ⊆ C) :
    S.delta (V.image e) = meanWidth V := by
  have hV : V.Nonempty := ⟨0, h0⟩
  have : Nonempty V := hV.to_subtype
  have hray (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : V) : t • v.val ∈ C := by
    simpa using hC (interior_subset hO) (hVC v.property) (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
  apply S.delta_eq_meanWidth_of_patch_tangents hC e he h0 hVC
  · refine ⟨convex_Icc .., ?_⟩
    intro a ha b hb x y hx hy hxy
    let z (t : ℝ) (v : V) := t • v.val
    have H := hc (z a) (z b) (hray a ha) (hray b hb) (unit K V 2) (fun _ => (0 : Fin 2))
      (by simp [unit_entry]) y ⟨hy, by linarith⟩
    have hh : (fun i => e ((1-y) • z a i + y • z b i)) = e ∘ z (x*a + y*b) := by
      funext i
      simp only [Function.comp_def, z, show 1-y=x by linarith, add_smul, smul_smul]
    have hprice (t : ℝ) : S.toPricedSpace.price (e ∘ z t) (unit K V 2) =
        S.delta (V.image (fun v => e (t • v))) * Real.log 2 := by
      rw [S.price_unit_two]
      congr 2
      ext
      simp [Function.comp_def, z]
    rw [hh, hprice, hprice, hprice, show 1-y=x by linarith, ← mul_assoc, ← mul_assoc, ← add_mul]
      at H
    exact (mul_le_mul_iff_left₀ (Real.log_pos one_lt_two)).mp H
  · intro t ht v hv D hD _
    have hi : t • v ∈ interior C := by
      simpa using hC.combo_interior_closure_mem_interior hO (subset_closure (hVC hv))
        (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    let f := (AffineEquiv.constVAdd ℝ E (t • v)).toAffineMap
    apply S.tendsto_delta_div_eq_meanWidth_of_interior (C := f ⁻¹' C) (e := e ∘ f)
    · exact (show Continuous (fun x : E => t • v + x) by fun_prop).continuousAt.preimage_mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.mp hi)
    · intro x hx y hy
      rw [Function.comp_apply, Function.comp_apply, he _ hx _ hy]
      exact dist_add_left _ _ _
    · exact HasAffineConvexPriceOn.comp_affine hc f
    · exact hD

/-- Every nonempty finite configuration in an isometric convex Euclidean chart has
diagonal price equal to Gaussian mean width when the native tensor prices are jointly convex
on straight segments. The chart and the configuration may have any affine dimension. -/
theorem delta_eq_meanWidth_of_affineConvexPrice {C : Set E} (hC : Convex ℝ C)
    (e : E → Y) (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    (hc : S.HasAffineConvexPriceOn e C) {V : Finset E} (hV : V.Nonempty) (hVC : (V : Set E) ⊆ C) :
    S.delta (V.image e) = meanWidth V := by
  classical
  let H := convexHull ℝ (V : Set E)
  let P := affineSpan ℝ H
  have hH : Convex ℝ H := convex_convexHull ..
  have hVH : (V : Set E) ⊆ H := subset_convexHull ..
  have hHC : H ⊆ C := convexHull_min hVC hC
  obtain ⟨_, o, ho, rfl⟩ := (intrinsicInterior_nonempty hH).mpr (hV.to_set.mono hVH)
  let : Nonempty P := ⟨o⟩
  let d := Module.finrank ℝ P.direction
  let g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] P :=
    (stdOrthonormalBasis ℝ P.direction).repr.symm.toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.vaddConst ℝ o)
  let f := P.subtypeₐᵢ.comp g.toAffineIsometry
  have hg0 : g 0 = o := by simp [g]
  have hf (x) : f x = (g x : E) := rfl
  have hO : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (f ⁻¹' H) := by
    apply mem_interior_iff_mem_nhds.mpr
    exact g.continuous.continuousAt.preimage_mem_nhds (hg0 ▸ mem_interior_iff_mem_nhds.mp ho)
  let w (v : V) := g.symm ⟨v, subset_affineSpan ℝ H (hVH v.property)⟩
  let W := univ.image w
  have hWV : W.image f = V := by
    ext v
    simp only [W, image_image, mem_image, mem_univ, true_and, Function.comp_apply, hf, w,
      AffineIsometryEquiv.apply_symm_apply]
    simp
  have hW : W.Nonempty := by
    obtain ⟨v, hv⟩ := hV
    exact ⟨_, mem_image_of_mem w (mem_univ (⟨v, hv⟩ : V))⟩
  have hWH : (W : Set _) ⊆ f ⁻¹' H := by
    intro v hv
    exact hVH (hWV ▸ mem_image_of_mem f hv)
  have h0W : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (W : Set _) := by
    have hmap : f '' convexHull ℝ (W : Set _) = H := by
      rw [show (⇑f) = f.toAffineMap from rfl, f.toAffineMap.image_convexHull]
      exact congrArg (convexHull ℝ) (by simpa using congrArg (fun U : Finset E => (U : Set E)) hWV)
    obtain ⟨v, hv, hv0⟩ := hmap.symm ▸ (show f 0 ∈ H from (interior_subset hO : 0 ∈ f ⁻¹' H))
    exact f.injective hv0 ▸ hv
  have hfC : ∀ x ∈ f ⁻¹' H, ∀ y ∈ f ⁻¹' H, dist ((e ∘ f) x) ((e ∘ f) y) = dist x y := by
    intro x hx y hy
    exact (he _ (hHC hx) _ (hHC hy)).trans (f.isometry.dist_eq x y)
  have hpre : Convex ℝ (f ⁻¹' H) := hH.affine_preimage f.toAffineMap
  have hc' : S.HasAffineConvexPriceOn (e ∘ f) (f ⁻¹' H) := by
    intro I _ _ z u hz hu
    exact HasAffineConvexPriceOn.comp_affine hc f.toAffineMap z u
      (fun i => hHC (hz i)) (fun i => hHC (hu i))
  have h := S.delta_eq_meanWidth_of_centered_interior hpre (e ∘ f) hfC hc' hO
    (V := insert 0 W) (mem_insert_self ..) (by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact interior_subset hO
      · exact hWH hv)
  rw [image_insert, S.delta_insert_eq_of_mem_convexHull hpre (e ∘ f) hfC hW hWH h0W,
    meanWidth_insert_of_mem_convexHull hW h0W, ← meanWidth_image_affineIsometry f hW,
    ← image_image, hWV] at h
  exact h

/-- A native spectral space with jointly convex prices along CAT(0) geodesics satisfies
all diagonal-rate axioms, including the unrestricted Euclidean patch law. -/
theorem diagonalAxioms_of_geodesicConvexPrice {X : Type} [MetricSpace X] [DecidableEq X]
    (Q : SpectralSpace K X) (P : SubspaceExpr.SiteCone X) (hc : Q.HasConvexPrice P)
    (hgeo : ∀ x y : X, ∀ t ∈ Set.Icc (0 : ℝ) 1, CAT0.IsPointAt x y t (P.geo x y t)) :
    Cslib.DiagonalRate.Axioms Q.delta := by
  apply Q.diagonalAxioms_of_patch
  intro n C hC e he V hV hVC
  apply Q.delta_eq_meanWidth_of_affineConvexPrice hC e he _ hV hVC
  apply Q.hasAffineConvexPriceOn_of_geo P hc
  intro x hx y hy r hr
  have hm := hC hx hy (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  apply (hgeo _ _ r hr).eq_of_dist
  · rw [he _ hx _ hm, he _ hx _ hy, ← AffineMap.lineMap_apply_module, dist_left_lineMap,
      Real.norm_eq_abs, abs_of_nonneg hr.1]
  · rw [he _ hm _ hy, he _ hx _ hy, ← AffineMap.lineMap_apply_module, dist_lineMap_right,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2)]

end Cslib.PartyTensor.SpectralSpace
