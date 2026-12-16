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

The output coordinates and all nonpivot parameter ratios generate the concrete chart.
Its transcendence degree is bounded by the number of original table parameters.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open MvPolynomial Ideal
open scoped nonZeroDivisors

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
    · rw [h, hOne]; exact S.one_mem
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

/-- The original rational parameter field bounds the transcendence degree on every chart. -/
theorem trdeg_graphChart_le (j : Option (Param m s n)) :
    Algebra.trdeg k (graphChartEval k m s n j).range ≤ Fintype.card (Param m s n) := by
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
  exact h.trans_eq hK

/-- The chart equations before scalar compression, with every parameter hyperplane passing
through the chosen rational point. -/
@[expose] noncomputable def graphPointForms (j : Option (Param m s n))
    (P : (graphChartEval k m s n j).range →ₐ[k] k) :
    DegreeIndex m n ⊕ Fin (Fintype.card (Param m s n)) → (graphChartEval k m s n j).range :=
  chartPointForms P (graphChartOutput k m s n j)
    (graphChartCoord k m s n j ∘ (Fintype.equivFin (Param m s n)).symm)

/-- A compressed finite intersection and a deformed component through the specified graph
point, using the original parse-table parameter index for every equation. -/
@[expose] def HasCompressedGraphCurve [Fintype (DegreeIndex m n)] (j : Option (Param m s n))
    (P : (graphChartEval k m s n j).range →ₐ[k] k) (v : Param m s n → k) : Prop :=
  let R := ↥(graphChartEval k m s n j).range
  ∃ a : Param m s n → k,
    let D := weightedCut (graphPointForms k m s n j P) cutExponent ∘ a
    let g (i : Param m s n) := Polynomial.C (D i) + Polynomial.X *
      Polynomial.C (graphChartCoord k m s n j i - algebraMap k R (v i))
    Module.Finite k (R ⧸ span (Set.range D)) ∧
      Polynomial.HasDominantCurve k g (RingHom.ker P.toRingHom)

/-- A rational point on any standard graph chart lies on a dominant curve from exactly the
encoded weighted cuts when the coefficient field covers all component exclusions. -/
theorem hasCompressedGraphCurve_of_card [Fintype (DegreeIndex m n)]
    (j : Option (Param m s n)) (P : (graphChartEval k m s n j).range →ₐ[k] k) (v : Param m s n → k)
    (hcard : ∀ l < Fintype.card (Param m s n), ∀ a : Fin l → k,
      let I := span (Set.range (weightedCut (graphPointForms k m s n j P) cutExponent ∘ a))
      ((I.minimalPrimes.ncard * ((n + 1) ^ m + Fintype.card (Param m s n)) : ℕ) : ℕ∞) <
        ENat.card k) : HasCompressedGraphCurve k m s n j P v := by
  classical
  let R := (graphChartEval k m s n j).range
  let E := Fintype.equivFin (Param m s n)
  let z := graphChartCoord k m s n j ∘ E.symm
  let y := graphChartOutput k m s n j
  have hz : AlgebraicIndependent k z := (algebraicIndependent_graphChartCoord k m s n j).comp
    E.symm E.symm.injective
  have hgen : Algebra.adjoin k (Set.range (Sum.elim y z)) = ⊤ := by
    simpa only [Set.Sum.elim_range, z, EquivLike.range_comp, y] using
      adjoin_graphChart_coordinates k m s n j
  obtain ⟨a, ha, p, hp, hpm, htr, hdim⟩ := exists_compressed_cut_curve_at_point P y z
    (le_antisymm (trdeg_graphChart_le k m s n j) (by simpa using hz.lift_cardinalMk_le_trdeg))
    hgen (v ∘ E.symm) hcard
  refine ⟨a ∘ E, ?_⟩
  let D := weightedCut (graphPointForms k m s n j P) cutExponent ∘ a
  let g (i) := Polynomial.C (D i) + Polynomial.X *
    Polynomial.C (z i - algebraMap k R ((v ∘ E.symm) i))
  have hD : Set.range (weightedCut (graphPointForms k m s n j P) cutExponent ∘ (a ∘ E)) =
      Set.range D := EquivLike.range_comp D E
  have hg : Set.range (fun i => Polynomial.C (D (E i)) + Polynomial.X *
      Polynomial.C (graphChartCoord k m s n j i - algebraMap k R (v i))) = Set.range g := by
    simpa only [Function.comp_def, g, z, E.symm_apply_apply] using EquivLike.range_comp g E
  refine ⟨hD ▸ ha, p, ?_, hpm, htr, hdim⟩
  change p ∈ (span (Set.range (fun i => Polynomial.C (D (E i)) + Polynomial.X *
    Polynomial.C (graphChartCoord k m s n j i - algebraMap k R (v i))))).minimalPrimes
  rwa [hg]

/-- In particular, over an infinite field every rational graph point admits the finite
compressed cut intersection and its deformed curve for every displacement. -/
theorem hasCompressedGraphCurve_of_infinite [Infinite k] [Fintype (DegreeIndex m n)]
    (j : Option (Param m s n)) (P : (graphChartEval k m s n j).range →ₐ[k] k)
    (v : Param m s n → k) : HasCompressedGraphCurve k m s n j P v := by
  apply hasCompressedGraphCurve_of_card k m s n j P v
  intro l hl a
  rw [ENat.card_eq_top_of_infinite]
  exact ENat.natCast_lt_top _

/-- Characteristic descent of a target in the image closure produces a concrete compressed
curve through a graph point with the prescribed outputs over every algebraic closure in
the selected characteristic. -/
theorem exists_prime_with_compressed_graph_curve {L : Type*} [Field L] [CharZero L]
    (m s n E : ℕ) [Fintype (DegreeIndex m n)] (hn : 1 ≤ n) (hE : 0 < E) (c : DegreeIndex m n → ℤ)
    (hc : (fun v => (c v : L)) ∈ zeroLocus L (vanishingIdeal L (coefficientImage L m s n))) :
    let h := (s + 1) * m + (s + 1) ^ 3 * (n + 1) ^ 2
    let d := 2 * n - 1
    let B := max 1 (max m (n * (s + 1) ^ 2))
    ∃ p, p.Prime ∧ p ≤ 2 ^ (2 * (Nat.clog 2 E + B * d + (d + 1) * (h + 1) * (h + 1) * 3 + 8)) ∧
      ¬p ∣ E ∧ ∀ (K : Type*) [Field K] [CharP K p] [IsAlgClosed K],
        ∃ (j : Option (Param m s n)) (ξ : (graphChartEval K m s n j).range →ₐ[K] K),
          (∀ i, ξ (graphChartOutput K m s n j i) = (c i : K)) ∧
          ∀ v : Param m s n → K, HasCompressedGraphCurve K m s n j ξ v := by
  obtain ⟨p, hp, hb, hpE, hpoint⟩ := exists_prime_with_graph_point m s n E hn hE c hc
  refine ⟨p, hp, hb, hpE, fun K _ _ _ => ?_⟩
  obtain ⟨j, ξ, _, hc⟩ := hpoint K
  exact ⟨j, ξ, hc, hasCompressedGraphCurve_of_infinite K m s n j ξ⟩

end Cslib.Circuits.Arithmetic.ParseTable
