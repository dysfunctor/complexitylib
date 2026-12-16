/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CutCurve
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphDeformation
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Finite weighted cuts on a projective parse-table graph chart

On a standard chart of the compactified parse-table graph, the output coordinates and the
nonpivot parameter ratios generate the coordinate ring, and its transcendence degree is the
number of table parameters. At a rational point of the chart, the weighted combinations of the
coordinate hyperplanes through that point therefore cut the chart down to a finite
intersection of one equation per table parameter.

## Main definitions

* `graphChartOutput`: an output coordinate on a graph chart.
* `graphPointForms`: the output and parameter coordinates minus their values at a rational
  point of the chart.

## Main results

* `adjoin_graphChart_coordinates`: the output coordinates and nonpivot parameter ratios
  generate the chart coordinate ring.
* `trdeg_graphChart_eq`: every chart has transcendence degree equal to the number of table
  parameters.
* `exists_finite_graph_weightedCuts`: over an infinite field, some weighted cuts of the point
  forms, one per table parameter, have a finite intersection.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open MvPolynomial Ideal

variable (k : Type*) [Field k] (m s n : ℕ)

/-- The output coordinate on the affine chart of the projective parse-table graph. -/
@[expose] noncomputable def graphChartOutput (j : Option (Param m s n)) (a : DegreeIndex m n) :
    (graphChartEval k m s n j).range :=
  (graphChartEval k m s n j).rangeRestrict (X (.inr a))

/-- Output coordinates and nonpivot parameter ratios generate the chart coordinate algebra. -/
theorem adjoin_graphChart_coordinates (j : Option (Param m s n)) :
    Algebra.adjoin k (Set.range (Sum.elim (graphChartOutput k m s n j)
      (graphChartCoord k m s n j))) = ⊤ := by
  classical
  let G := graphChartEval k m s n j
  let π := G.rangeRestrict
  let Z := graphChartCoord k m s n j
  let Y := graphChartOutput k m s n j
  let S := Algebra.adjoin k (Set.range (Sum.elim Y Z))
  have hZ (i : Param m s n) : Z i ∈ S := Algebra.subset_adjoin ⟨.inr i, rfl⟩
  have hY (i : DegreeIndex m n) : Y i ∈ S := Algebra.subset_adjoin ⟨.inl i, rfl⟩
  have hOne : π (X (.inl j)) = 1 := by
    apply Subtype.ext
    change G (X (.inl j)) = 1
    cases j <;> simp [G, graphChartEval]
  apply top_unique
  have hgen : Algebra.adjoin k (Set.range (π ∘ X)) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, ← aeval_unique π, AlgHom.range_eq_top]
    exact G.rangeRestrict_surjective
  rw [← hgen, Algebra.adjoin_le_iff]
  rintro _ ⟨l, rfl⟩
  change π (X l) ∈ S
  cases l with
  | inr a => exact hY a
  | inl l =>
    by_cases h : l = j
    · rw [h, hOne]
      exact S.one_mem
    cases j with
    | none =>
      cases l with
      | none => exact (h rfl).elim
      | some i => exact hZ i
    | some a =>
      cases l with
      | none => simpa only [Z, graphChartCoord, Option.elim_some, ite_true, G, π] using hZ a
      | some i =>
        have hia : i ≠ a := fun hi => h (congrArg some hi)
        simpa only [Z, graphChartCoord, Option.elim_some, ite_eq_right hia, G, π] using hZ i

/-- Every standard graph chart has transcendence degree equal to the number of table
parameters: it embeds in the rational parameter field and contains as many independent
coordinates. -/
theorem trdeg_graphChart_eq (j : Option (Param m s n)) :
    Algebra.trdeg k (graphChartEval k m s n j).range = Fintype.card (Param m s n) := by
  let K := FractionRing (MvPolynomial (Param m s n) k)
  let φ := algebraMap (MvPolynomial (Param m s n) k) K
  let : Algebra.IsAlgebraic (MvPolynomial (Param m s n) k) K :=
    IsLocalization.isAlgebraic K (nonZeroDivisors _)
  have hx : IsTranscendenceBasis k (fun i : Param m s n => φ (X i)) :=
    (IsTranscendenceBasis.mvPolynomial (Param m s n) k).algebraMap_comp
  have h := trdeg_le_of_injective (graphChartEval k m s n j).range.val Subtype.val_injective
  have hK : Algebra.trdeg k K = Fintype.card (Param m s n) := by
    apply Cardinal.lift_inj.{_, 0}.mp
    simpa only [Cardinal.mk_fintype, Cardinal.lift_natCast] using
      hx.lift_cardinalMk_eq_trdeg.symm
  refine le_antisymm (h.trans_eq hK) ?_
  simpa using (algebraicIndependent_graphChartCoord k m s n j).lift_cardinalMk_le_trdeg

/-- The output and nonpivot parameter coordinates minus their values at a rational point of
the chart, with the parameters indexed by `Fin`. -/
@[expose] noncomputable def graphPointForms (j : Option (Param m s n))
    (P : (graphChartEval k m s n j).range →ₐ[k] k) :
    DegreeIndex m n ⊕ Fin (Fintype.card (Param m s n)) → (graphChartEval k m s n j).range :=
  chartPointForms P (graphChartOutput k m s n j)
    (graphChartCoord k m s n j ∘ (Fintype.equivFin (Param m s n)).symm)

/-- Over an infinite field, at a rational point of any standard graph chart, some weighted
cuts of the point forms, one for each table parameter, have a finite intersection. -/
theorem exists_finite_graph_weightedCuts [Infinite k] [Fintype (DegreeIndex m n)]
    (j : Option (Param m s n)) (P : (graphChartEval k m s n j).range →ₐ[k] k) :
    ∃ a : Param m s n → k, Module.Finite k ((graphChartEval k m s n j).range ⧸
      span (Set.range (weightedCut (graphPointForms k m s n j P) cutExponent ∘ a))) := by
  let E := Fintype.equivFin (Param m s n)
  let z := graphChartCoord k m s n j ∘ E.symm
  have hgen : Algebra.adjoin k (Set.range (Sum.elim (graphChartOutput k m s n j) z)) = ⊤ := by
    simpa only [Set.Sum.elim_range, z, EquivLike.range_comp] using
      adjoin_graphChart_coordinates k m s n j
  obtain ⟨a, ha, -⟩ := exists_compressed_cut_curve_at_point P (graphChartOutput k m s n j) z
    (trdeg_graphChart_eq k m s n j) hgen 0 fun _ _ _ => by
      rw [ENat.card_eq_top_of_infinite]
      exact ENat.natCast_lt_top _
  have hD : Set.range (weightedCut (graphPointForms k m s n j P) cutExponent ∘ (a ∘ E)) =
      Set.range (weightedCut (graphPointForms k m s n j P) cutExponent ∘ a) :=
    EquivLike.range_comp (weightedCut (graphPointForms k m s n j P) cutExponent ∘ a) E
  exact ⟨a ∘ E, hD ▸ ha⟩

end Cslib.Circuits.Arithmetic.ParseTable
