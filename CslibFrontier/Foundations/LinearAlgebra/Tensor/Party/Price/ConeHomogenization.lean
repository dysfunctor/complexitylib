/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Blowup
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierCone

/-!
# Homogenizing spectral prices on a metric cone

Convexity from the cone tip makes every rescaled nonzero tensor price monotone along a
ray. Its right limit is finite and the simultaneous spectral blowup realizes all these limits.
A homothety preserves CAT(0) geodesic interpolation by uniqueness, so the limiting prices
are jointly convex as well as homogeneous.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 2.3][OpenAI2026HamiltonianPermanent]
-/

public section

open Filter Finset
open scoped Topology

namespace Cslib.PartyTensor.SpectralSpace

variable {K X : Type} [Field K] [MetricSpace X] [DecidableEq X]
  (S : SpectralSpace K X) (P : SubspaceExpr.SiteCone X)

/-- Joint convexity from the tip gives a finite ordinary limit for the price per unit
scale of each nonzero tensor. -/
theorem exists_tendsto_dilated_price (hc : S.HasConvexPrice P)
    {I : Type} [Fintype I] [DecidableEq I] (z : I → X) (T : PartyTensor K I)
    (y : ∀ i, T.Index i) (hy : T.entry y ≠ 0) :
    ∃ d : ℝ, Tendsto (fun h : ℝ => S.toPricedSpace.price (P.dil h ∘ z) T / h)
      (𝓝[>] 0) (𝓝 d) := by
  let p (h : ℝ) := S.toPricedSpace.price (P.dil h ∘ z) T / h
  have htip : S.toPricedSpace.price (fun _ : I => P.tip) T = 0 :=
    S.toPricedSpace.price_const P.tip hy
  have hmono : MonotoneOn p (Set.Ioi 0) := by
    intro a ha b hb hab
    have h := hc (fun _ => P.tip) (P.dil b ∘ z) T y hy (a / b) (div_nonneg ha.le hb.le)
      ((div_le_one hb).mpr hab)
    simp only [P.geo_tip, Function.comp_apply, P.dil_mul, div_mul_cancel₀ _ hb.ne', htip,
      mul_zero, zero_add] at h
    exact (div_le_div_iff₀ ha hb).mpr (by
      calc
        _ ≤ (a / b * S.toPricedSpace.price (P.dil b ∘ z) T) * b :=
          mul_le_mul_of_nonneg_right h hb.le
        _ = _ := by field_simp [hb.ne'])
  let A := p '' Set.Ioi 0
  have hA : A.Nonempty := ⟨_, 1, zero_lt_one, rfl⟩
  have hb : BddBelow A := ⟨0, by
    rintro _ ⟨h, hh, rfl⟩
    apply div_nonneg _ hh.le
    rcases isEmpty_or_nonempty I with he | he
    · rw [S.price_isEmpty]
    exact mul_nonneg (S.delta_nonneg _)
      (Real.log_nonneg ((S.point _).toUpperFunctional.one_le hy))⟩
  refine ⟨sInf A, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with h hh
    exact ha.trans_le (csInf_le hb ⟨h, hh, rfl⟩)
  · intro a ha
    obtain ⟨_, ⟨b, hb', rfl⟩, hba⟩ := exists_lt_of_csInf_lt hA ha
    filter_upwards [Ioo_mem_nhdsGT hb'] with h hh
    exact (hmono hh.1 hb' hh.2.le).trans_lt hba

/-- Choose a homogeneous and jointly geodesically convex spectral system on a metric cone.
All its nonzero tensor prices are ordinary derivatives of the original prices under dilation;
wire distances are preserved at every scale. -/
theorem exists_homogeneous_of_geodesicConvexPrice (hc : S.HasConvexPrice P)
    (hd : ∀ h : ℝ, 0 < h → ∀ x y : X, dist (P.dil h x) (P.dil h y) = h * dist x y)
    (hg : ∀ x y : X, ∀ r ∈ Set.Icc (0 : ℝ) 1, CAT0.IsPointAt x y r (P.geo x y r)) :
    ∃ Q : SpectralSpace K X, Q.HasHomogeneousPrice P ∧ Q.HasConvexPrice P ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → X) (T : PartyTensor K I)
        (y : ∀ i, T.Index i), T.entry y ≠ 0 → Tendsto
          (fun h : ℝ => S.toPricedSpace.price (P.dil h ∘ z) T / h) (𝓝[>] 0)
          (𝓝 (Q.toPricedSpace.price z T)) := by
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨Q, _, hp⟩ := S.exists_of_tendsto_prices P.dil (S.exists_tendsto_dilated_price P hc)
    (fun x y => tendsto_const_nhds.congr' (hpos.mono fun h hh => by
      simp only [hd h hh x y, inv_mul_cancel_left₀ hh.ne']))
  refine ⟨Q, ?_, ?_, hp⟩
  · intro I _ _ z T y hy c hc'
    have hchange : Tendsto (fun h : ℝ => h * c) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hpos.mono fun _ hh => mul_pos hh hc'⟩
      simpa using ((continuous_id.mul_const c).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    apply tendsto_nhds_unique (hp (fun i => P.dil c (z i)) T y hy)
    apply (tendsto_const_nhds.mul ((hp z T y hy).comp hchange)).congr'
    filter_upwards [hpos] with h hh
    dsimp [Function.comp_def]
    simp_rw [P.dil_mul]
    field_simp [hh.ne', hc'.ne']
  · intro I _ _ z w T y hy r hr hr'
    apply le_of_tendsto_of_tendsto (hp (fun i => P.geo (z i) (w i) r) T y hy)
      ((tendsto_const_nhds.mul (hp z T y hy)).add (tendsto_const_nhds.mul (hp w T y hy)))
    filter_upwards [hpos] with h hh
    have hmap (x y : X) : P.dil h (P.geo x y r) = P.geo (P.dil h x) (P.dil h y) r := by
      apply (hg _ _ r ⟨hr, hr'⟩).eq_of_dist
      · rw [hd h hh, hd h hh, (hg x y r ⟨hr, hr'⟩).dist_left hr hr']; ring
      · rw [hd h hh, hd h hh, (hg x y r ⟨hr, hr'⟩).dist_right hr hr']; ring
    have hle := div_le_div_of_nonneg_right (hc (P.dil h ∘ z) (P.dil h ∘ w) T y hy r hr hr') hh.le
    simpa only [Function.comp_def, hmap, add_div, mul_div_assoc] using hle

end Cslib.PartyTensor.SpectralSpace
