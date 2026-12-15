/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.PatchWidth

/-!
# Comparing a radial expansion with tangent configurations

On an isometric convex patch, a finite set lying in the current convex hull can be adjoined
at zero cost. Submodularity therefore compares the price increment for each expanding vertex
with its increment on a smaller copy of the configuration attached at that vertex. The
comparison holds at a finite positive step before taking any tangent limits.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma
  2.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Cslib.DiagonalRate

namespace Cslib.PartyTensor.SpectralSpace

variable {K Y : Type} [Field K] [Infinite K] [PseudoMetricSpace Y] [DecidableEq Y]
  (S : SpectralSpace K Y) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The price increase of a finite family of new sites is at most the sum of the increases
measured on arbitrary nonempty local configurations inside the original hull. -/
theorem delta_image_sub_le_sum_local {C : Set E} (hC : Convex ℝ C) (e : E → Y)
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) {A : Finset E}
    (hA : A.Nonempty) (hAC : (A : Set E) ⊆ C) {ι : Type*} (F : Finset ι)
    (z : ι → E) (R : ι → Finset E) (hn : ∀ i ∈ F, (R i).Nonempty)
    (hs : ∀ i ∈ F, (R i : Set E) ⊆ convexHull ℝ (A : Set E)) :
    S.delta (F.image (e ∘ z)) - S.delta (A.image e) ≤
      ∑ i ∈ F, (S.delta ((insert (z i) (R i)).image e) - S.delta ((R i).image e)) := by
  classical
  let B := A.image e
  let Z (i) := e (z i)
  have hstep (i) (hi : i ∈ F) :
      S.delta (insert (Z i) B) - S.delta B ≤
        S.delta ((insert (z i) (R i)).image e) - S.delta ((R i).image e) := by
    let U := (R i ∪ A).image e
    have hU : S.delta U = S.delta B :=
      S.delta_image_union_eq_of_subset_hull hC e he hA hAC _ (hs i hi)
    have hBU : B ⊆ U := image_subset_image subset_union_right
    have hm := S.delta_mono (insert_subset_insert (Z i) hBU)
    have hd := S.delta_insert_le ((hn i hi).image e)
      (image_subset_image (subset_union_left (s₂ := A))) (Z i)
    rw [show S.delta ((R i ∪ A).image e) = _ from hU] at hd
    rw [image_insert]
    linarith
  have hall (G : Finset ι) (hG : G ⊆ F) :
      S.delta (G.image Z ∪ B) - S.delta B ≤ ∑ i ∈ G,
        (S.delta ((insert (z i) (R i)).image e) - S.delta ((R i).image e)) := by
    induction G using Finset.induction_on with
    | empty => simp
    | insert i G hi ih =>
      rw [image_insert, insert_union, sum_insert hi]
      have hd := S.delta_insert_le (hA.image e) (subset_union_right (s₁ := G.image Z)) (Z i)
      linarith [ih ((subset_insert ..).trans hG), hstep i (hG (mem_insert_self ..))]
  have hm := S.delta_mono (subset_union_left (s₁ := F.image Z) (s₂ := B))
  exact (sub_le_sub_right hm _).trans (hall F Subset.rfl)

/-- Compare the radial step from `tV` to `(t+h)V` with tangent configurations of size
`hM` at each vertex of `tV`. This uses only the isometry on the convex patch. -/
theorem delta_radial_sub_le_sum {k : ℕ} {C : Set (EuclideanSpace ℝ (Fin k))}
    (hC : Convex ℝ C) (e : EuclideanSpace ℝ (Fin k) → Y)
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    {V : Finset (EuclideanSpace ℝ (Fin k))} (hV : V.Nonempty) {t h M : ℝ}
    (ht : 0 < t) (hh : 0 ≤ h) (hM : 0 ≤ M) (hle : h * M ≤ t)
    (hC₀ : ∀ v ∈ V, t • v ∈ C) :
    S.delta (V.image (fun v => e ((t + h) • v))) - S.delta (V.image (fun v => e (t • v))) ≤
      ∑ v ∈ V, (S.delta ((insert v (vertexDirections V v M)).image
        (fun d => e (t • v + h • d))) - S.delta ((vertexDirections V v M).image
          (fun d => e (t • v + h • d)))) := by
  let A := V.image (fun v => t • v)
  let R (v : EuclideanSpace ℝ (Fin k)) :=
    (vertexDirections V v M).image (fun d => t • v + h • d)
  have hs (v) (hv : v ∈ V) : (R v : Set (EuclideanSpace ℝ (Fin k))) ⊆ convexHull ℝ ↑A := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
    have hl : h * M / t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (mul_nonneg hh hM) ht.le, (div_le_one ht).mpr hle⟩
    have hh' := (convex_convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin k)))).segment_subset
      (subset_convexHull ℝ _ (mem_image_of_mem (t • ·) hv))
      (subset_convexHull ℝ _ (mem_image_of_mem (t • ·) hw)) (lineMap_mem_segment ℝ _ _ hl)
    convert hh' using 1
    rw [AffineMap.lineMap_apply_module', ← smul_sub t w v, smul_smul, smul_smul,
      div_mul_cancel₀ _ ht.ne', add_comm]
  have hcA : (A : Set _) ⊆ C := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    exact hC₀ w hw
  have hmain := S.delta_image_sub_le_sum_local hC e he (hV.image (t • ·)) hcA V
    (fun v => (t + h) • v) R (fun v _ => (hV.image _).image _) hs
  simpa [A, R, image_insert, image_image, Function.comp_def, add_smul] using hmain

end Cslib.PartyTensor.SpectralSpace
