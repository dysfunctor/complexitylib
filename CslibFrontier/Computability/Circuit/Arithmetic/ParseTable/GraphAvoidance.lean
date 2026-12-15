/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphCutCurve
public import CslibFrontier.Foundations.RingTheory.MvPolynomial.HypersurfaceImage
import CslibFrontier.Foundations.RingTheory.AffinePointHeight
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Generic avoidance on a compactified parse-table graph

One constant displacement removes a prescribed hypersurface from every
time-dominant prime of the deformed weighted cuts. In particular the component
through the chosen graph point can have its generic point on the original
finite-parameter chart, even when its center is at infinity.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Ideal Polynomial

variable {k : Type*} [Field k] {m s n : ℕ}

/-- The ratio of the finite-chart homogenizing coordinate to the chosen pivot.
Its zero locus is the boundary of the original finite-parameter chart. -/
@[expose] noncomputable def graphChartBoundary (j : Option (Param m s n)) :
    (graphChartEval k m s n j).range :=
  (graphChartEval k m s n j).rangeRestrict (MvPolynomial.X (.inl none))

/-- The finite-parameter locus is dense in every standard graph chart. -/
theorem graphChartBoundary_ne_zero (j : Option (Param m s n)) :
    graphChartBoundary (k := k) j ≠ 0 := by
  intro h
  have hh := congrArg Subtype.val h
  change graphChartEval k m s n j (MvPolynomial.X (.inl none)) = 0 at hh
  cases j <;> simp [graphChartEval] at hh

/-- Choose a displacement over the constant field which avoids a prescribed
hypersurface on every time-dominant prime of the deformed graph cuts. -/
theorem exists_graph_displacement_avoiding [Infinite k]
    (j : Option (Param m s n)) (D : Param m s n → (graphChartEval k m s n j).range)
    {b : Polynomial (graphChartEval k m s n j).range} (hb : b ≠ 0) :
    ∃ v : Param m s n → k, ∀ p : Ideal (Polynomial (graphChartEval k m s n j).range),
      p.IsPrime → Transcendental k (Ideal.Quotient.mk p
        (Polynomial.X : Polynomial (graphChartEval k m s n j).range)) →
      (∀ i, Polynomial.C (D i) + Polynomial.X *
        Polynomial.C (graphChartCoord k m s n j i - algebraMap k _ (v i)) ∈ p) → b ∉ p := by
  let R := (graphChartEval k m s n j).range
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hR : Ring.KrullDimLE (Fintype.card (Param m s n)) R :=
    Algebra.krullDimLE_of_trdeg_le (trdeg_graphChart_le k m s n j)
  have hdim : ringKrullDim (Polynomial R) ≤ Fintype.card (Option (Param m s n)) := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, Fintype.card_option,
      Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Ring.krullDimLE_iff.mp hR) _
  obtain ⟨v, hv⟩ := MvPolynomial.exists_displacement_avoiding (k := k) hdim Polynomial.X
    (fun i => Polynomial.C (D i) + Polynomial.X * Polynomial.C (graphChartCoord k m s n j i)) hb
  refine ⟨v, fun p hp ht hg => hv p hp ht fun i => ?_⟩
  have he : Polynomial.C (D i) + Polynomial.X *
      Polynomial.C (graphChartCoord k m s n j i - algebraMap k R (v i)) =
      Polynomial.C (D i) + Polynomial.X * Polynomial.C (graphChartCoord k m s n j i) -
        Polynomial.X * algebraMap k (Polynomial R) (v i) := by
    rw [Polynomial.algebraMap_apply, map_sub]
    ring
  exact he ▸ hg i

/-- A finite intersection of fixed weighted chart cuts gives a time-dominant
component for every displacement, with the prescribed point at time zero. -/
theorem hasDominantCurve_of_finite_graph_weightedCuts [Fintype (DegreeIndex m n)]
    (j : Option (Param m s n)) (P : (graphChartEval k m s n j).range →ₐ[k] k)
    (a v : Param m s n → k)
    (hfin : Module.Finite k ((graphChartEval k m s n j).range ⧸
      span (Set.range (weightedCut (graphPointForms k m s n j P) cutExponent ∘ a)))) :
    let R := ↥(graphChartEval k m s n j).range
    let D := weightedCut (graphPointForms k m s n j P) cutExponent ∘ a
    let g (i : Param m s n) := Polynomial.C (D i) + Polynomial.X *
      Polynomial.C (graphChartCoord k m s n j i - algebraMap k R (v i))
    HasDominantCurve k R _ g (RingHom.ker P.toRingHom) :=
  hasDominantCurve_of_finite_graph_cuts j P
    (weightedCut (graphPointForms k m s n j P) cutExponent ∘ a) v
    (by simp [weightedCut, graphPointForms, chartPointForms]) hfin

/-- A rational point on any chart has a curve from exactly the compressed weighted
cuts whose time-dominant component avoids the boundary at its generic point. -/
theorem exists_compressed_graph_curve_off_boundary [Infinite k] [Fintype (DegreeIndex m n)]
    (hn : 1 ≤ n) (j : Option (Param m s n)) (P : (graphChartEval k m s n j).range →ₐ[k] k) :
    let R := ↥(graphChartEval k m s n j).range
    letI : CommRing (Polynomial R) := inferInstance
    ∃ (a v : Param m s n → k),
      let D := weightedCut (graphPointForms k m s n j P) cutExponent ∘ a
      let g (i : Param m s n) := Polynomial.C (D i) + Polynomial.X *
        Polynomial.C (graphChartCoord k m s n j i - algebraMap k R (v i))
      Module.Finite k (R ⧸ span (Set.range D)) ∧
        ∃ p : Ideal (Polynomial R), p ∈ (span (Set.range g)).minimalPrimes ∧
          p < (RingHom.ker P.toRingHom).comap constantCoeff ∧
          Transcendental k (Ideal.Quotient.mk p (Polynomial.X : Polynomial R)) ∧
          Algebra.trdeg k (Polynomial R ⧸ p) = 1 ∧
          Polynomial.C (graphChartBoundary j) ∉ p := by
  obtain ⟨a, hfin, _⟩ := hasCompressedGraphCurve_of_infinite k m s n hn j P (fun _ => 0)
  let D := weightedCut (graphPointForms k m s n j P) cutExponent ∘ a
  obtain ⟨v, hv⟩ := exists_graph_displacement_avoiding j D
    (Polynomial.C_ne_zero.mpr (graphChartBoundary_ne_zero j))
  refine ⟨a, v, hfin, ?_⟩
  obtain ⟨p, hp, hpm, ht, hdim⟩ :=
    hasDominantCurve_of_finite_graph_weightedCuts j P a v hfin
  exact ⟨p, hp, hpm, ht, hdim, hv p hp.isPrime ht
    (fun i => hp.1.2 (subset_span (Set.mem_range_self i)))⟩

end Cslib.Circuits.Arithmetic.ParseTable
