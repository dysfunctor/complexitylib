/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphPoint
public import CslibFrontier.Foundations.RingTheory.DominantComponent
public import CslibFrontier.Foundations.RingTheory.MvPolynomial.ProjectiveChartBasis
import CslibFrontier.Foundations.RingTheory.AffinePointHeight
import CslibFrontier.Foundations.RingTheory.FiniteGeometricPoints
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Deformation of the compactified parse-table graph

Each graph chart contains a full set of independent affine coordinates. When cuts
through a chosen point isolate finitely many geometric points, their linear deformation
therefore gives a curve through that point with transcendental time.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open MvPolynomial

variable (k : Type*) [Field k] (m s n : ℕ)

/-- The affine chart coordinates, omitting the pivot whose ratio is identically one. -/
@[expose] noncomputable def graphChartCoord (j : Option (Param m s n)) (i : Param m s n) :
    (graphChartEval k m s n j).range := by
  classical
  let l := j.elim (some i) (fun a => if i = a then none else some i)
  exact (graphChartEval k m s n j).rangeRestrict (X (.inl l))

/-- Every standard projective graph chart contains as many independent coordinates as
there are table parameters. This includes charts centered at parameter infinity. -/
theorem algebraicIndependent_graphChartCoord (j : Option (Param m s n)) :
    AlgebraicIndependent k (graphChartCoord k m s n j) := by
  classical
  let K := FractionRing (MvPolynomial (Param m s n) k)
  let φ := algebraMap (MvPolynomial (Param m s n) k) K
  let x (i : Param m s n) := φ (X i)
  let : Algebra.IsAlgebraic (MvPolynomial (Param m s n) k) K :=
    IsLocalization.isAlgebraic K (nonZeroDivisors _)
  have hx : IsTranscendenceBasis k x :=
    (IsTranscendenceBasis.mvPolynomial (Param m s n) k).algebraMap_comp
  apply AlgebraicIndependent.of_comp (graphChartEval k m s n j).range.val
  cases j with
  | none =>
    convert hx.1 using 1
    funext i
    change graphChartEval k m s n none (X (.inl (some i))) = x i
    simp [graphChartEval, x, φ, K]
  | some a =>
    convert (isTranscendenceBasis_chartCoordinates a x hx).1 using 1
    funext i
    change graphChartEval k m s n (some a) (X (.inl (if i = a then none else some i))) = _
    by_cases hi : i = a <;> simp [graphChartEval, chartCoordinates_apply, x, φ, K, hi]

/-- A curve component through the specified point at time zero with transcendental time. -/
@[expose] def HasDominantCurve (k R I : Type*) [Field k] [CommRing R] [Algebra k R]
    (f : I → Polynomial R) (m : Ideal R) : Prop :=
  ∃ p ∈ (Ideal.span (Set.range f)).minimalPrimes, p < m.comap Polynomial.constantCoeff ∧
    Transcendental k (Ideal.Quotient.mk p Polynomial.X) ∧ Algebra.trdeg k (Polynomial R ⧸ p) = 1

open Ideal Polynomial in
variable {k m s n} in
/-- A finite intersection of a square system of chart cuts gives a time-dominant
component for every displacement, with the prescribed point at time zero. -/
theorem hasDominantCurve_of_finite_graph_cuts
    (j : Option (Param m s n)) (P : (graphChartEval k m s n j).range →ₐ[k] k)
    (D : Param m s n → (graphChartEval k m s n j).range) (v : Param m s n → k)
    (hP : ∀ i, P (D i) = 0)
    (hfin : Module.Finite k ((graphChartEval k m s n j).range ⧸
      span (Set.range D))) :
    let R := ↥(graphChartEval k m s n j).range
    let g (i : Param m s n) := Polynomial.C (D i) + Polynomial.X *
      Polynomial.C (graphChartCoord k m s n j i - algebraMap k R (v i))
    HasDominantCurve k R _ g (RingHom.ker P.toRingHom) := by
  intro R g
  have : (RingHom.ker P.toRingHom).IsMaximal := RingHom.ker_isMaximal_of_surjective _
    (fun a => ⟨algebraMap k R a, P.commutes a⟩)
  have he (i : Param m s n) : constantCoeff (g i) = D i := by simp [g]
  have : Module.Finite k (R ⧸ span (Set.range (fun i => constantCoeff (g i)))) := by
    rw [show (fun i => constantCoeff (g i)) = D from funext he]
    exact hfin
  refine exists_dominant_component_of_finite_fiber k g (RingHom.ker P.toRingHom) ?_ ?_
  · intro i
    rw [he]
    exact hP i
  simpa only [ENat.card_eq_coe_fintype_card] using
    Ideal.card_le_height_of_algebraicIndependent (algebraicIndependent_graphChartCoord k m s n j)
      (RingHom.ker P.toRingHom)

/-- Through a rational graph point on a finite cut intersection there is a component
of the deformed graph which dominates the time line and has transcendence degree one. -/
theorem exists_curve_of_graph_cuts {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K]
    (j : Option (Param m s n)) (ξ : (graphChartEval k m s n j).range →ₐ[k] k)
    (D : Param m s n → (graphChartEval k m s n j).range) (v : Param m s n → k)
    (hD : ∀ i, ξ (D i) = 0)
    (hfin : {g : (graphChartEval k m s n j).range →ₐ[k] K | ∀ i, g (D i) = 0}.Finite) :
    let R := ↥(graphChartEval k m s n j).range
    let f (i : Param m s n) : Polynomial R := Polynomial.C (D i) +
      Polynomial.X * Polynomial.C (graphChartCoord k m s n j i - algebraMap k R (v i))
    HasDominantCurve k R _ f (RingHom.ker ξ.toRingHom) := by
  exact hasDominantCurve_of_finite_graph_cuts j ξ D v hD
    (Ideal.finite_quotient_of_finite_geometric_fiber D hfin)

end Cslib.Circuits.Arithmetic.ParseTable
