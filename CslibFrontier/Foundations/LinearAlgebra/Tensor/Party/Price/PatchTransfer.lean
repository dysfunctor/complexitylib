/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.PatchIncrements
public import Mathlib.Analysis.Convex.Slope

/-!
# From tangent prices to the Euclidean patch law

For a finite configuration based at the origin, suppose that rescaled prices at interior
points of radial segments converge to the Euclidean mean width on the translation space.
The finite-step comparison and Gaussian increment limit bound the secant slopes from above;
the tangent limit at the origin bounds them from below. Transport supplies continuity up to
the boundary.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma
  2.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Filter Finset Cslib.DiagonalRate
open scoped Topology NNReal

namespace Cslib.PartyTensor.SpectralSpace

variable {K Y : Type} [Field K] [Infinite K] [PseudoMetricSpace Y] [DecidableEq Y]
  (S : SpectralSpace K Y) {k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin k)

omit [PseudoMetricSpace Y] in
private theorem image_univ_vertex (V : Finset E) (z : E → Y) :
    univ.image (fun v : V => z v) = V.image z := by
  ext w
  simp

omit [Infinite K] in
/-- Transport gives continuity in the radial parameter, including the boundary of a patch. -/
theorem continuousOn_delta_radial {C : Set E} (e : E → Y)
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) {V : Finset E}
    (hV : V.Nonempty) (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ V, t • v ∈ C) :
    ContinuousOn (fun t : ℝ => S.delta (V.image (fun v => e (t • v)))) (Set.Icc 0 1) := by
  have : Nonempty V := hV.to_subtype
  let L : ℝ≥0 := ∑ v : V, ‖(v : E)‖₊
  apply LipschitzOnWith.continuousOn (K := L)
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro a ha b hb
  let z (t : ℝ) (v : V) := e (t • (v : E))
  have ht := S.toPricedSpace.transport (z a) (z b) (unit K V 2)
    (y := fun _ => (0 : Fin 2)) (by simp [unit_entry])
  rw [S.price_unit_two, S.price_unit_two, ← sub_mul, abs_mul, abs_of_pos (Real.log_pos one_lt_two)]
    at ht
  have hd (v : V) : dist (z a v) (z b v) = |a - b| * ‖(v : E)‖ := by
    change dist (e (a • (v : E))) (e (b • (v : E))) = _
    rw [he _ (hC a ha _ v.property) _ (hC b hb _ v.property), dist_eq_norm,
      ← sub_smul, norm_smul, Real.norm_eq_abs]
  change _ ≤ ∑ p : V, dist (z a p) (z b p) * Real.log (Fintype.card (Fin 2)) at ht
  simp only [hd, Fintype.card_fin, Nat.cast_ofNat, ← sum_mul, ← mul_sum] at ht
  have hh := (mul_le_mul_iff_left₀ (Real.log_pos one_lt_two)).mp ht
  rw [show univ.image (z a) = _ from image_univ_vertex V (fun v => e (a • v)),
    show univ.image (z b) = _ from image_univ_vertex V (fun v => e (b • v))] at hh
  simpa [Real.dist_eq, L, mul_comm] using hh

omit [Infinite K] in
/-- Simultaneous geodesic convexity of tensor prices implies convexity of the radial
diagonal price when the patch sends radial segments to the specified geodesics. -/
theorem convexOn_delta_radial_of_geo (C : SubspaceExpr.SiteCone Y) (hc : S.HasConvexPrice C)
    (e : E → Y) {V : Finset E} (hV : V.Nonempty)
    (hgeo : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ V, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      C.geo (e (a • v)) (e (b • v)) r = e (((1 - r) * a + r * b) • v)) :
    ConvexOn ℝ (Set.Icc 0 1) (fun t : ℝ => S.delta (V.image (fun v => e (t • v)))) := by
  have : Nonempty V := hV.to_subtype
  refine ⟨convex_Icc .., ?_⟩
  intro a ha b hb x y hx hy hxy
  let z (t : ℝ) (v : V) := e (t • (v : E))
  have h := hc (z a) (z b) (unit K V 2) (fun _ => (0 : Fin 2)) (by simp [unit_entry])
    y hy (by linarith)
  have hh : (fun i : V => C.geo (z a i) (z b i) y) = z (x * a + y * b) := by
    funext i
    simpa only [z, show 1 - y = x by linarith] using
      hgeo a ha b hb i i.property y ⟨hy, by linarith⟩
  have hprice (t : ℝ) : S.toPricedSpace.price (z t) (unit K V 2) =
      S.delta (V.image (fun v => e (t • v))) * Real.log 2 := by
    rw [S.price_unit_two, show univ.image (z t) = _ from image_univ_vertex V (fun v => e (t • v))]
  rw [hh, hprice, hprice, hprice, show 1 - y = x by linarith,
    ← mul_assoc, ← mul_assoc, ← add_mul] at h
  exact (mul_le_mul_iff_left₀ (Real.log_pos one_lt_two)).mp h

/-- A radial configuration has width equal to its diagonal rate when all the tangent
prices on the rays from the origin have the Euclidean mean-width limit. Directions are
required only in the linear span of the finite configuration. -/
theorem delta_eq_meanWidth_of_patch_tangents {C : Set E} (hC : Convex ℝ C) (e : E → Y)
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) {V : Finset E} (h0 : 0 ∈ V)
    (hVC : (V : Set E) ⊆ C)
    (hc : ConvexOn ℝ (Set.Icc 0 1) (fun t : ℝ => S.delta (V.image (fun v => e (t • v)))))
    (htan : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ v ∈ V, ∀ D : Finset E, D.Nonempty →
      (D : Set E) ⊆ Submodule.span ℝ (V : Set E) →
        Tendsto (fun h : ℝ => S.delta (D.image (fun d => e (t • v + h • d))) / h)
          (𝓝[>] 0) (𝓝 (meanWidth D))) :
    S.delta (V.image e) = meanWidth V := by
  let F (t : ℝ) := S.delta (V.image (fun v => e (t • v)))
  change ConvexOn ℝ (Set.Icc 0 1) F at hc
  have hV : V.Nonempty := ⟨0, h0⟩
  have hmem (t : ℝ) (ht : t ∈ Set.Icc 0 1) (v) (hv : v ∈ V) : t • v ∈ C := by
    simpa using hC (hVC h0) (hVC hv) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hF0 : F 0 = 0 := by
    simp only [F, zero_smul, image_const hV]
    rw [← insert_eq_of_mem (mem_singleton_self (e 0)), S.delta_pair, dist_self]
  have hlim₀ : Tendsto (fun h => F h / h) (𝓝[>] 0) (𝓝 (meanWidth V)) := by
    simpa [F] using htan 0 ⟨le_rfl, zero_lt_one⟩ 0 h0 V hV Submodule.subset_span
  have hEq : Set.EqOn F (fun t => meanWidth V * t) (Set.Ioo 0 1) := by
    intro t ht
    have hLo : meanWidth V ≤ F t / t := by
      apply le_of_tendsto hlim₀
      filter_upwards [Ioo_mem_nhdsGT ht.1] with h hh
      simpa only [hF0, sub_zero] using hc.secant_mono_aux2 (by simp) ⟨ht.1.le, ht.2.le⟩ hh.1 hh.2
    have hHi : F t / t ≤ meanWidth V := by
      apply ge_of_tendsto' (tendsto_sum_meanWidth_vertexDirections h0)
      intro n
      let D (v : E) := vertexDirections V v n
      have hD (v : E) : (D v).Nonempty := hV.image _
      have hspan (v) (hv : v ∈ V) : (D v : Set E) ⊆ Submodule.span ℝ (V : Set E) := by
        rintro _ hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span hw)
          (Submodule.subset_span hv))
      let p (v : E) (h : ℝ) (A : Finset E) := S.delta (A.image (fun d => e (t • v + h • d)))
      have hls (v) (hv : v ∈ V) : Tendsto (fun h => (p v h (insert v (D v)) - p v h (D v)) / h)
          (𝓝[>] 0) (𝓝 (meanWidth (insert v (D v)) - meanWidth (D v))) := by
        simp only [sub_div]
        apply Tendsto.sub (htan t ⟨ht.1.le, ht.2⟩ v hv _ (insert_nonempty ..) ?_)
          (htan t ⟨ht.1.le, ht.2⟩ v hv _ (hD v) (hspan v hv))
        rw [coe_insert]
        exact Set.insert_subset (Submodule.subset_span hv) (hspan v hv)
      apply ge_of_tendsto (tendsto_finsetSum V hls)
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2),
        Ioo_mem_nhdsGT (div_pos ht.1 (show 0 < (n : ℝ) + 1 by positivity))] with h hh hn
      have hsmall : h * n ≤ t := by
        have := (lt_div_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mp hn.2
        nlinarith [hh.1]
      have hinc := S.delta_radial_sub_le_sum hC e he hV ht.1 hh.1.le (Nat.cast_nonneg n) hsmall
        (hmem t ⟨ht.1.le, ht.2.le⟩)
      have hsl := hc.slope_mono_adjacent (by simp : (0 : ℝ) ∈ Set.Icc 0 1)
        (show t + h ∈ Set.Icc 0 1 from ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩) ht.1
        (lt_add_of_pos_right _ hh.1)
      change (F t - F 0) / _ ≤ (F (t + h) - F t) / _ at hsl
      rw [hF0, sub_zero, sub_zero, add_sub_cancel_left] at hsl
      rw [← sum_div]
      exact hsl.trans (div_le_div_of_nonneg_right hinc hh.1.le)
    exact (div_eq_iff ht.1.ne').mp (le_antisymm hHi hLo)
  have hall := hEq.of_subset_closure (S.continuousOn_delta_radial e he hV hmem)
    (by fun_prop) Set.Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
  simpa [F] using hall (show (1 : ℝ) ∈ Set.Icc 0 1 by simp)

end Cslib.PartyTensor.SpectralSpace
