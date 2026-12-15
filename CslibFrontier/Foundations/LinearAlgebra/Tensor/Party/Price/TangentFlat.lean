/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Blowup
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.PolytopeApproximation
public import Mathlib.Analysis.Convex.Slope

/-!
# Spectral tangent flats inside Euclidean patches

Around an interior chart point, convexity gives ordinary limits of the rescaled prices
of all nonzero tensors. A simultaneous spectral blowup represents these prices on the whole
translation space. Its dilation and affine interpolation laws follow by change of scale
and by taking limits. The homogeneous flat law then identifies each tangent diagonal limit.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Homogeneous flat
  prices][OpenAI2026EuclideanSpectrum]
-/

public section

open Filter Finset Cslib.DiagonalRate
open scoped Topology

namespace Cslib.PartyTensor.SpectralSpace

variable {K Y : Type} [Field K] [PseudoMetricSpace Y] [DecidableEq Y] (S : SpectralSpace K Y)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint convexity of tensor prices when the leg positions vary on straight segments in
a Euclidean chart. -/
@[expose] def HasAffineConvexPriceOn (e : E → Y) (C : Set E) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (z w : I → E), (∀ i, z i ∈ C) → (∀ i, w i ∈ C) →
    ∀ (T : PartyTensor K I) (y : ∀ i, T.Index i), T.entry y ≠ 0 → ∀ r ∈ Set.Icc (0 : ℝ) 1,
      S.toPricedSpace.price (fun i => e ((1 - r) • z i + r • w i)) T ≤
        (1 - r) * S.toPricedSpace.price (e ∘ z) T + r * S.toPricedSpace.price (e ∘ w) T

/-- Joint convexity on a site cone restricts to any chart taking affine interpolation
to the cone's geodesic interpolation. -/
theorem hasAffineConvexPriceOn_of_geo (P : SubspaceExpr.SiteCone Y) (hp : S.HasConvexPrice P)
    {C : Set E} (e : E → Y) (he : ∀ x ∈ C, ∀ y ∈ C, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      e ((1 - r) • x + r • y) = P.geo (e x) (e y) r) : S.HasAffineConvexPriceOn e C := by
  intro I _ _ z w hz hw T y hy r hr
  simpa only [fun i => he _ (hz i) _ (hw i) r hr, Function.comp_def] using
    hp (e ∘ z) (e ∘ w) T y hy r hr.1 hr.2

/-- The usual affine interpolation and scalar multiplication make a normed vector space a cone. -/
@[expose] def affineSiteCone (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    SubspaceExpr.SiteCone E where
  tip := 0
  dil c x := c • x
  dil_one := one_smul ℝ
  dil_zero := zero_smul ℝ
  dil_mul := smul_smul
  continuous_dil := fun _ => by fun_prop
  geo x y r := (1 - r) • x + r • y
  geo_self := fun x t => by rw [← add_smul, sub_add_cancel, one_smul]
  geo_tip := fun _ _ => by simp

private theorem exists_tendsto_secant {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hf0 : f 0 = 0)
    (hn : ∀ x, 0 ≤ f x) (hc : ConvexOn ℝ (Set.Icc 0 b) f) :
    ∃ d : ℝ, Tendsto (fun h => f h / h) (𝓝[>] 0) (𝓝 d) := by
  let A := (fun h => f h / h) '' Set.Ioc 0 b
  have hA : A.Nonempty := ⟨_, b, ⟨hb, le_rfl⟩, rfl⟩
  have hB : BddBelow A := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact div_nonneg (hn x) hx.1.le⟩
  refine ⟨sInf A, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    filter_upwards [Ioo_mem_nhdsGT hb] with h hh
    exact ha.trans_le (csInf_le hB ⟨h, ⟨hh.1, hh.2.le⟩, rfl⟩)
  · intro a ha
    obtain ⟨_, ⟨x, hx, rfl⟩, hxa⟩ := exists_lt_of_csInf_lt hA ha
    filter_upwards [Ioo_mem_nhdsGT hx.1] with h hh
    have hle := hc.secant_mono_aux2 (x := 0) (y := h) (z := x)
      (by simp [hb.le]) ⟨hx.1.le, hx.2⟩ hh.1 hh.2
    exact (by simpa [hf0] using hle : f h / h ≤ f x / x).trans_lt hxa

private theorem eventually_sites_mem {C : Set E} (hC : C ∈ 𝓝 (0 : E)) {I : Type} [Finite I]
    (z : I → E) : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ i, h • z i ∈ C := by
  apply eventually_all.mpr
  intro i
  exact (show Tendsto (fun h : ℝ => h • z i) (𝓝 0) (𝓝 0) by
    simpa using (show Continuous (fun h : ℝ => h • z i) by fun_prop).tendsto (0 : ℝ)).eventually hC

/-- Ordinary right limits of every rescaled nonzero tensor price exist at an interior
chart origin with jointly convex prices. -/
theorem exists_tendsto_rescaled_price {C : Set E} (hC : C ∈ 𝓝 (0 : E)) (e : E → Y)
    (hc : S.HasAffineConvexPriceOn e C) {I : Type} [Fintype I] [DecidableEq I]
    (z : I → E) (T : PartyTensor K I) (y : ∀ i, T.Index i) (hy : T.entry y ≠ 0) :
    ∃ d : ℝ, Tendsto (fun h : ℝ => S.toPricedSpace.price (fun i => e (h • z i)) T / h)
      (𝓝[>] 0) (𝓝 d) := by
  obtain ⟨b, hb, hmem⟩ := Metric.mem_nhds_iff.mp (eventually_sites_mem hC z)
  let p (h : ℝ) := S.toPricedSpace.price (fun i => e (h • z i)) T
  have hf : p 0 = 0 := by
    simpa [p] using S.toPricedSpace.price_const (I := I) (e 0) hy
  have hp (a : ℝ) : 0 ≤ p a := by
    rcases isEmpty_or_nonempty I with he | he
    · exact (S.price_isEmpty _ _).ge
    exact mul_nonneg (S.delta_nonneg _)
      (Real.log_nonneg ((S.point _).toUpperFunctional.one_le hy))
  apply exists_tendsto_secant (half_pos hb) hf hp
  refine ⟨convex_Icc .., ?_⟩
  intro a ha b' hb' r s hr hs hrs
  have hz (t : ℝ) (ht : t ∈ Set.Icc 0 (b / 2)) : ∀ i, t • z i ∈ C :=
    hmem (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
  have h := hc _ _ (hz a ha) (hz b' hb') T y hy s ⟨hs, by linarith⟩
  simpa [p, Function.comp_def, show 1 - s = r by linarith, add_smul, smul_smul, smul_eq_mul] using h

/-- Blow up an interior chart point. The resulting spectral space on all directions has
homogeneous and jointly convex prices and realizes ordinary right limits of the rates. -/
theorem exists_tangent_flat [DecidableEq E] {C : Set E} (hC : C ∈ 𝓝 (0 : E)) (e : E → Y)
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) (hc : S.HasAffineConvexPriceOn e C) :
    ∃ Q : SpectralSpace K E, Q.HasHomogeneousPrice (affineSiteCone E) ∧
      Q.HasConvexPrice (affineSiteCone E) ∧ ∀ A : Finset E,
        Tendsto (fun h : ℝ => S.delta (A.image fun x => e (h • x)) / h)
          (𝓝[>] 0) (𝓝 (Q.delta A)) := by
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hm (x y : E) : Tendsto (fun h : ℝ => h⁻¹ * dist (e (h • x)) (e (h • y)))
      (𝓝[>] 0) (𝓝 (dist x y)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hpos, (eventually_sites_mem hC (fun _ : Unit => x)).filter_mono
      nhdsWithin_le_nhds, (eventually_sites_mem hC (fun _ : Unit => y)).filter_mono
      nhdsWithin_le_nhds] with h hh hx hy
    rw [he _ (hx ()) _ (hy ()), dist_smul₀, Real.norm_eq_abs, abs_of_pos hh,
      inv_mul_cancel_left₀ hh.ne']
  obtain ⟨Q, hdiag, hp⟩ := S.exists_of_tendsto_prices (fun h x => e (h • x))
    (fun z T y hy => S.exists_tendsto_rescaled_price hC e hc z T y hy) hm
  refine ⟨Q, ?_, ?_, hdiag⟩
  · intro I _ _ z T y hy c hc'
    have hchange : Tendsto (fun h : ℝ => h * c) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hpos.mono fun _ hh => mul_pos hh hc'⟩
      simpa using ((continuous_id.mul_const c).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    apply tendsto_nhds_unique (hp (fun i => c • z i) T y hy)
    apply (tendsto_const_nhds.mul ((hp z T y hy).comp hchange)).congr'
    filter_upwards [hpos] with h hh
    dsimp [Function.comp_def]
    simp_rw [smul_smul]
    field_simp [hh.ne', hc'.ne']
  · intro I _ _ z w T y hy r hr hr'
    apply le_of_tendsto_of_tendsto (hp (fun i => (1-r) • z i + r • w i) T y hy)
      ((tendsto_const_nhds.mul (hp z T y hy)).add (tendsto_const_nhds.mul (hp w T y hy)))
    filter_upwards [hpos, (eventually_sites_mem hC z).filter_mono nhdsWithin_le_nhds,
      (eventually_sites_mem hC w).filter_mono nhdsWithin_le_nhds] with h hh hz hw
    have hb := div_le_div_of_nonneg_right (hc _ _ hz hw T y hy r ⟨hr, hr'⟩) hh.le
    simpa only [smul_add, smul_comm h (1-r), smul_comm h r, Function.comp_def, add_div,
      mul_div_assoc] using hb

/-- At an interior point of an isometric Euclidean chart with jointly convex prices, every
finite nonempty set of directions has Gaussian mean width as its tangent rate. -/
theorem tendsto_delta_div_eq_meanWidth_of_interior [Infinite K] {k : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin k))} (hC : C ∈ 𝓝 0) (e : EuclideanSpace ℝ (Fin k) → Y)
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) (hc : S.HasAffineConvexPriceOn e C)
    {A : Finset (EuclideanSpace ℝ (Fin k))} (hA : A.Nonempty) :
    Tendsto (fun h : ℝ => S.delta (A.image fun x => e (h • x)) / h)
      (𝓝[>] 0) (𝓝 (meanWidth A)) := by
  classical
  obtain ⟨Q, hhom, hconv, hlim⟩ := S.exists_tangent_flat hC e he hc
  have hw := Q.delta_eq_meanWidth_of_homogeneous_flat id isometry_id _ hhom hconv
    (fun _ => rfl) (fun x y => by
      change (1 - 1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • (x + y)
      module) hA
  exact (by simpa using hw) ▸ hlim A

end Cslib.PartyTensor.SpectralSpace
