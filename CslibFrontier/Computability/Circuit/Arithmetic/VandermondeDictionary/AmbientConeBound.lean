/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Normed.PiLpDist
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.ConeSources
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.EuclideanSiteCone
import CslibFrontier.Foundations.Geometry.FiniteHilbertCoordinates
public import CslibFrontier.Probability.LampChart.ProductTheorem
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.RelativePatch
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.SpectralConvexity

/-!
# The no-ports dictionary bound from prices on the padded Euclidean cones

A product class without ports gives the pointwise lamp certificate through its lamp sources,
and the ambient Hadamard class contains such a class by the product theorem.
The lower and upper prices for the same dictionary then give the count in Section 9 of
[Anonymous2026MonotoneCNF]. If the original member metrics are wire prices over the field,
finite products in the no-ports subclass realize every finite configuration on the Hilbert-padded
member cones. Their spectral systems then supply the required prices.
-/

public section

namespace Cslib.Circuits

open Cslib.CAT0 Cslib.PartyTensor Cslib.DiagonalRate Cslib.Probability.LampChart

/-- The Section 9 dictionary bound over an infinite field, for a product class without ports
whose Hilbert-padded cone metrics are wire prices over the field. -/
theorem noPortsDictionaryBound_of_conePrices {K : Type} [Field K] [Infinite K]
    (M : LampClass)
    (hprice : ∀ (Y : Type) [MetricSpace Y] [DecidableEq (WithLp 2 (Y × SpareHilbert))],
      M.Mem Y → EuclideanCone Y → IsPrice K (dist : WithLp 2 (Y × SpareHilbert) → _ → ℝ)) :
    NoPortsDictionaryBound K := by
  have hreal : ConeSpectralRealizations K M.Mem := by
    intro Y _ _ hY C
    have := M.cat0 _ hY
    let C' := C.withHilbert SpareHilbert
    have hgeo (x y : WithLp 2 (Y × SpareHilbert)) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
        IsPointAt x y t (C'.toSiteCone.geo x y t) := by
      rw [C'.toSiteCone_geo ht.1 ht.2]
      exact isPointAt_geod x y ht.1 ht.2
    obtain ⟨Q, hh, hQ⟩ := SpectralSpace.exists_homogeneous_convex_of_isPrice C'.toSiteCone
      (hprice Y hY C)
      (fun t ht x y => by
        change dist (C'.dilate |t| x) (C'.dilate |t| y) = t * dist x y
        rw [abs_of_pos ht, C'.dist_dilate_dilate ht.le]) hgeo
    exact ⟨Q, C'.toSiteCone, rfl, hh, hQ, Q.diagonalAxioms_of_geodesicConvexPrice _ hQ hgeo⟩
  obtain ⟨κ, hκ, lamp, hlamp, radius, hradius, hcert⟩ :=
    Placement.exists_certificate_eventually_of_lampSources M.toLampSources
  exact noPortsDictionaryBound_of_dictionarySources
    (dictionarySourcesOfConeCertificates M.Mem M.cat0 hreal hκ hlamp hradius hcert)

private theorem isPrice_padded_of_product_subclass {K : Type} [Field K] (L : LampClass)
    (hprice : ∀ (Y : Type) [MetricSpace Y], L.Mem Y → IsPrice K (dist : Y → Y → ℝ))
    {Y : Type} [MetricSpace Y] (hY : L.Mem Y) (C : EuclideanCone Y) :
    IsPrice K (dist : WithLp 2 (Y × SpareHilbert) → _ → ℝ) := by
  classical
  obtain ⟨Z, hZ⟩ := L.toHadamardClass.exists_nontrivial_member_of_not_hasPorts L.noPorts
  obtain ⟨a, b, hab⟩ := hZ.exists_pair_ne
  apply isPrice_of_finset
  intro A
  let p : A → WithLp 2 (Y × SpareHilbert) := Subtype.val
  obtain ⟨n, c, hc, f, hf⟩ := exists_finite_padded_hilbert_coordinates p hab
  obtain ⟨R, emb, hdist⟩ := Z.scale c hc
  let V := PiLp 2 (fun _ : Fin n => R.Y)
  let w (i : A) : V := WithLp.toLp 2 fun k => emb (f i k)
  let H : Member L.toHadamardClass :=
    ⟨V, L.pi (Fin n) (fun _ => R.Y) (fun _ => R.mem), ⟨WithLp.toLp 2 fun _ => R.ne.some⟩⟩
  let B : Member L.toHadamardClass := ⟨Y, hY, ⟨C.tip⟩⟩
  obtain ⟨W, g, hg⟩ := B.prod H
  let t (i : A) : W.Y := g ((p i).fst, w i)
  have ht (i j : A) : dist (t i) (t j) = dist (p i) (p j) := by
    apply (pow_left_inj₀ dist_nonneg dist_nonneg (by decide : 2 ≠ 0)).mp
    calc
      dist (t i) (t j) ^ 2 = dist (p i).fst (p j).fst ^ 2 + dist (w i) (w j) ^ 2 := hg _ _
      _ = _ := by rw [hf i j, Cslib.ForMathlib.PiLp.dist_sq_eq_sum]; simp [w, hdist]
  simpa only [ht] using (hprice W.Y W.mem).comp t

/-- If every member metric is a field wire price, the no-ports class supplies the full
dictionary bound. A product subclass realizes each finite Hilbert-padded configuration. -/
theorem noPortsDictionaryBound_of_memberPrices {K : Type} [Field K] [Infinite K]
    (M : HadamardClass) (hi : M.IsometryInvariant) (hu : M.ClosedUnderUltralimits)
    (hn : ¬RotationMap.HasPorts fun i : Member M => i.Y)
    (hprice : ∀ (Y : Type) [MetricSpace Y], M.Mem Y → IsPrice K (dist : Y → Y → ℝ)) :
    NoPortsDictionaryBound K := by
  obtain ⟨L, hL, -, -⟩ := M.exists_product_subclass_of_not_hasPorts hi hu hn
  exact noPortsDictionaryBound_of_conePrices L
    (fun _ _ _ hY C => isPrice_padded_of_product_subclass L (fun Y _ hy => hprice Y (hL hy)) hY C)

end Cslib.Circuits
