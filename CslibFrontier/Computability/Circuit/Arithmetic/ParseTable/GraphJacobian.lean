/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphAvoidance
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.ChartEquation
public import CslibFrontier.Foundations.RingTheory.MvPolynomial.BoundedRationalRelations
public import CslibFrontier.Foundations.RingTheory.MvPolynomial.ProjectiveChartBasis
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import Mathlib.RingTheory.Localization.Algebra
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-!
# The Jacobian on the finite-parameter part of the graph

The cleared quotient-rule determinant is independent of the displacement. Its
leading coefficient in time is the determinant of the standard coordinate
transition, times a power of its nonzero denominator. Clearing denominators in
the graph ring then lets one displacement avoid both this determinant's zero
locus and the boundary on every time-dominant component.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Ideal MvPolynomial
open scoped Matrix

universe u v

variable {k : Type u} [Field k] {m s n : ℕ}

private abbrev ChartRing (k : Type*) [Field k] {m s n : ℕ} (j : Option (Param m s n)) :=
  ↥(graphChartEval k m s n j).range

private abbrev OverlapRing (k : Type*) [Field k] {m s n : ℕ} (j : Option (Param m s n)) :=
  Localization.Away (graphChartBoundary (k := k) j)

private noncomputable def parameterRatio (j : Option (Param m s n)) (i : Param m s n) :
    ChartRing k j := (graphChartEval k m s n j).rangeRestrict (X (.inl (some i)))

private noncomputable def overlapParameters (j : Option (Param m s n)) (i : Param m s n) :
    OverlapRing k j :=
  algebraMap (ChartRing k j) _ (parameterRatio j i) *
    IsLocalization.Away.invSelf (graphChartBoundary (k := k) j)

private noncomputable def overlapToAmbient (j : Option (Param m s n)) :
    OverlapRing k j →ₐ[k] FractionRing (MvPolynomial (Param m s n) k) :=
  IsLocalization.Away.liftAlgHom (graphChartBoundary (k := k) j)
    (f := (graphChartEval k m s n j).range.val)
    (isUnit_iff_ne_zero.mpr (Subtype.val_injective.ne (graphChartBoundary_ne_zero j)))

private theorem overlapToAmbient_algebraMap (j : Option (Param m s n)) (r : ChartRing k j) :
    overlapToAmbient (k := k) j (algebraMap (ChartRing k j) (OverlapRing k j) r) = r.val := by
  simp [overlapToAmbient, IsLocalization.Away.liftAlgHom_apply]

private theorem overlapToAmbient_injective (j : Option (Param m s n)) :
    Function.Injective (overlapToAmbient (k := k) j) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (graphChartBoundary (k := k) j))
    (overlapToAmbient (k := k) j).toRingHom).mpr
  intro r r'
  change _ ↔ overlapToAmbient (k := k) j (algebraMap (ChartRing k j) (OverlapRing k j) r) =
    overlapToAmbient (k := k) j (algebraMap (ChartRing k j) (OverlapRing k j) r')
  rw [overlapToAmbient_algebraMap, overlapToAmbient_algebraMap]
  exact ⟨fun h => (overlapToAmbient_algebraMap j r).symm.trans
      ((congrArg (overlapToAmbient (k := k) j) h).trans (overlapToAmbient_algebraMap j r')),
    fun h => congrArg (algebraMap (ChartRing k j) (OverlapRing k j)) (Subtype.ext h)⟩

private theorem overlapToAmbient_overlapParameters (j : Option (Param m s n)) (i : Param m s n) :
    overlapToAmbient (k := k) j (overlapParameters j i) =
      algebraMap (MvPolynomial (Param m s n) k) _ (X i) := by
  let F := FractionRing (MvPolynomial (Param m s n) k)
  let x (i : Param m s n) := algebraMap (MvPolynomial (Param m s n) k) F (X i)
  let b := graphChartBoundary (k := k) j
  have hratio : (parameterRatio (k := k) j i).val = x i * b.val := by
    change graphChartEval k m s n j (X (.inl (some i))) =
      x i * graphChartEval k m s n j (X (.inl none))
    simp [graphChartEval, x, F, div_eq_mul_inv]
  have hinv : b.val * overlapToAmbient (k := k) j (IsLocalization.Away.invSelf b) = 1 := by
    simpa only [map_mul, overlapToAmbient_algebraMap, map_one] using
      congrArg (overlapToAmbient (k := k) j)
        (IsLocalization.Away.mul_invSelf (S := OverlapRing k j) b)
  change overlapToAmbient (k := k) j (overlapParameters j i) = x i
  rw [overlapParameters, map_mul, overlapToAmbient_algebraMap, hratio, mul_assoc, hinv, mul_one]

private theorem overlap_denominator (j : Option (Param m s n)) :
    aeval (overlapParameters (k := k) j) (chartDenominator (k := k) j) *
      algebraMap (ChartRing k j) (OverlapRing k j) (graphChartBoundary (k := k) j) = 1 := by
  classical
  apply overlapToAmbient_injective (k := k) j
  rw [map_mul, map_one, overlapToAmbient_algebraMap, comp_aeval_apply]
  change aeval _ (chartDenominator (k := k) j) *
    graphChartEval k m s n j (X (.inl none)) = 1
  cases j with
  | none => simp [graphChartEval, chartDenominator]
  | some a =>
    let F := FractionRing (MvPolynomial (Param m s n) k)
    have ha : algebraMap (MvPolynomial (Param m s n) k) F (X a) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero a)
    simp [graphChartEval, chartDenominator, overlapToAmbient_overlapParameters, ha, F]

private theorem overlap_chartCoord (j : Option (Param m s n)) (i : Param m s n) :
    aeval (overlapParameters (k := k) j) (chartNumerator (k := k) j i) *
      algebraMap (ChartRing k j) (OverlapRing k j) (graphChartBoundary (k := k) j) =
      algebraMap (ChartRing k j) (OverlapRing k j) (graphChartCoord k m s n j i) := by
  classical
  apply overlapToAmbient_injective (k := k) j
  rw [map_mul, overlapToAmbient_algebraMap, overlapToAmbient_algebraMap, comp_aeval_apply]
  change aeval _ (chartNumerator (k := k) j i) * graphChartEval k m s n j (X (.inl none)) = _
  cases j with
  | none =>
    change _ = graphChartEval k m s n none (X (.inl (some i)))
    simp [chartNumerator, graphChartEval, overlapToAmbient_overlapParameters]
  | some a =>
    by_cases h : i = a
    · subst i
      simp [chartNumerator, graphChartCoord]
    · have hz : (graphChartCoord k m s n (some a) i).val =
          graphChartEval k m s n (some a) (X (.inl (some i))) := by
        simp [graphChartCoord, h]
      rw [hz]
      simp [chartNumerator, graphChartEval, overlapToAmbient_overlapParameters, Ne.symm h,
        div_eq_mul_inv]

private theorem overlap_graphOutput (j : Option (Param m s n)) (i : DegreeIndex m n) :
    aeval (overlapParameters (k := k) j)
      (MvPolynomial.map (Int.castRingHom k) (coord m s n i.val)) =
      algebraMap (ChartRing k j) (OverlapRing k j) (graphChartOutput k m s n j i) := by
  apply overlapToAmbient_injective (k := k) j
  rw [overlapToAmbient_algebraMap, comp_aeval_apply]
  simp only [overlapToAmbient_overlapParameters]
  have he : aeval (fun i : Param m s n => algebraMap (MvPolynomial (Param m s n) k)
      (FractionRing _) (X i)) = IsScalarTower.toAlgHom k (MvPolynomial (Param m s n) k)
        (FractionRing (MvPolynomial (Param m s n) k)) := by
    apply algHom_ext
    intro i
    simp
  rw [he]
  change _ = graphChartEval k m s n j (X (.inr i))
  simp [graphChartEval]


open Finset

variable [Fintype (DegreeIndex m n)]

/-- The constant offset of a weighted cut is the weighted sum of the output values at
the chosen chart point. -/
noncomputable def graphCutOffset (j : Option (Param m s n))
    (P : (graphChartEval k m s n j).range →ₐ[k] k) (a : k) : k :=
  ∑ i : DegreeIndex m n, P (graphChartOutput k m s n j i) * a ^ curveCode i

/-- The affine numerator for the chart-coordinate part of a weighted cut. -/
noncomputable def graphCutHyperplane (j : Option (Param m s n))
    (P : (graphChartEval k m s n j).range →ₐ[k] k) (a : k) : MvPolynomial (Param m s n) k :=
  ∑ l : Fin (Fintype.card (Param m s n)),
    let i := (Fintype.equivFin (Param m s n)).symm l
    (chartNumerator (k := k) j i -
      C (P (graphChartCoord k m s n j i)) * chartDenominator (k := k) j) *
      C (a ^ cutExponent (m := m) (n := n) (.inr l))

/-- The concrete polynomial in the time and original parameter variables for a weighted cut. -/
@[expose] noncomputable def graphClearedEquation (j : Option (Param m s n))
    (P : (graphChartEval k m s n j).range →ₐ[k] k) (a v : k) (i : Param m s n) :
    MvPolynomial (Option (Param m s n)) k :=
  chartEquation a (graphCutOffset j P a) v (chartDenominator (k := k) j) (graphCutHyperplane j P a)
    (chartNumerator (k := k) j i)

/-- One weighted cut is specified by its compression base and weighted output offset,
together with the coefficients of a single affine form in the chart coordinates. -/
structure GraphCutAdvice (I E : Type*) where
  /-- Base for the powers encoding multivariate output indices. -/
  base : E
  /-- Weighted target output at the chosen base. -/
  offset : E
  /-- Constant term of the weighted affine form on the projective chart. -/
  constant : E
  /-- Linear coefficients of the weighted affine form on the projective chart. -/
  linear : I → E

omit [Fintype (DegreeIndex m n)] in
/-- The affine numerator obtained by clearing the standard chart denominator. -/
@[expose] noncomputable def GraphCutAdvice.numerator
    (r : GraphCutAdvice (Param m s n) k) (j : Option (Param m s n)) :
    MvPolynomial (Param m s n) k :=
  C r.constant * chartDenominator j + ∑ i, C (r.linear i) * chartNumerator j i

/-- The polynomial represented by one cut row and its displacement, over the field
of these data. -/
@[expose] noncomputable def GraphCutAdvice.equation
    (r : GraphCutAdvice (Param m s n) k) (j : Option (Param m s n))
    (i : Param m s n) (v : k) : MvPolynomial (Option (Param m s n)) k :=
  chartEquation r.base r.offset v (chartDenominator j) (r.numerator j) (chartNumerator j i)

omit [Fintype (DegreeIndex m n)] in
private theorem map_chartDenominator {E : Type*} [Field E] (φ : E →+* k)
    (j : Option (Param m s n)) :
    map φ (chartDenominator (k := E) j) = chartDenominator (k := k) j := by
  cases j <;> simp [chartDenominator]

omit [Fintype (DegreeIndex m n)] in
private theorem map_chartNumerator {E : Type*} [Field E] (φ : E →+* k)
    (j : Option (Param m s n)) (i : Param m s n) :
    map φ (chartNumerator (k := E) j i) = chartNumerator (k := k) j i := by
  by_cases h : j = some i <;> simp [chartNumerator, h]

/-- After coefficient extension, the same short row represents the exact compressed
graph cut whenever its scalar offset and affine numerator match that cut. -/
theorem GraphCutAdvice.map_equation_eq_graphClearedEquation {E : Type*} [Field E]
    (φ : E →+* k) (r : GraphCutAdvice (Param m s n) E) (j : Option (Param m s n))
    (P : (graphChartEval k m s n j).range →ₐ[k] k) (i : Param m s n) (v : E)
    (hoffset : φ r.offset = graphCutOffset j P (φ r.base))
    (hnumerator : map φ (r.numerator j) = graphCutHyperplane j P (φ r.base)) :
    map φ (r.equation j i v) = graphClearedEquation j P (φ r.base) (φ v) i := by
  rw [GraphCutAdvice.equation, map_chartEquation, map_chartDenominator, map_chartNumerator,
    hoffset, hnumerator, graphClearedEquation]

/-- The equation of a stored cut row has degree at most twice the table output
degree, including the time variable. -/
theorem GraphCutAdvice.totalDegree_equation_le (hn : 1 ≤ n)
    (r : GraphCutAdvice (Param m s n) k) (j : Option (Param m s n))
    (i : Param m s n) (v : k) : (r.equation j i v).totalDegree ≤ 2 * n := by
  have hd : (chartDenominator (k := k) j).totalDegree ≤ 1 := by
    cases j <;> simp [chartDenominator]
  have hu (l : Param m s n) : (chartNumerator (k := k) j l).totalDegree ≤ 1 := by
    unfold chartNumerator
    split <;> simp
  refine totalDegree_chartEquation_le hn _ _ _ _ _ _ hd ?_ (hu i)
  unfold GraphCutAdvice.numerator
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
  · simpa only [totalDegree_C, Nat.zero_add] using hd
  · apply totalDegree_finsetSum_le
    intro l _
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, Nat.zero_add] using hu l)

/-- One specialization of the parse table and one affine sum evaluate a stored cut
row over its advice field. The chart numerators are variables or one, and the
denominator is a variable or one. -/
theorem GraphCutAdvice.eval_equation (r : GraphCutAdvice (Param m s n) k)
    (j : Option (Param m s n)) (i : Param m s n) (v t : k) (x : Param m s n → k) :
    let δ := j.elim 1 x
    let u := fun l => if j = some l then 1 else x l
    eval (fun o => o.elim t x) (r.equation j i v) =
      δ * (eval₂Hom (spec x) (fun l : Fin m => r.base ^ ((n + 1) ^ (l : ℕ)))
        (table m s n n (Fin.last s)) - r.offset) +
      (r.constant * δ + ∑ l, r.linear l * u l) + t * (u i - v * δ) := by
  have hd : eval x (chartDenominator (k := k) j) = j.elim 1 x := by
    cases j <;> simp [chartDenominator]
  have hu (l : Param m s n) : eval x (chartNumerator (k := k) j l) =
      if j = some l then 1 else x l := by
    by_cases hl : j = some l <;> simp [chartNumerator, hl]
  rw [GraphCutAdvice.equation, eval_chartEquation]
  simp only [GraphCutAdvice.numerator, hd, hu, map_add, map_mul, map_sum, eval_C]

/-- The cleared equations have total degree at most twice the output degree index,
including the deformation parameter. -/
theorem totalDegree_graphClearedEquation_le (hn : 1 ≤ n)
    (j : Option (Param m s n)) (P : (graphChartEval k m s n j).range →ₐ[k] k)
    (a v : k) (i : Param m s n) : (graphClearedEquation j P a v i).totalDegree ≤ 2 * n := by
  have hδ : (chartDenominator (k := k) j).totalDegree ≤ 1 := by
    cases j with
    | none => simp [chartDenominator]
    | some a => simp [chartDenominator]
  have hu (i : Param m s n) : (chartNumerator (k := k) j i).totalDegree ≤ 1 := by
    unfold chartNumerator
    split
    · simp
    · simp
  refine totalDegree_chartEquation_le hn _ _ _ _ _ _ hδ ?_ (hu i)
  unfold graphCutHyperplane
  apply totalDegree_finsetSum_le
  intro l _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, Nat.add_zero]
  apply (totalDegree_sub _ _).trans
  refine max_le (hu _) ((totalDegree_mul _ _).trans ?_)
  rwa [totalDegree_C, Nat.zero_add]

omit [Fintype (DegreeIndex m n)] in
private theorem overlap_coord_scaled (j : Option (Param m s n)) (i : Param m s n) :
    aeval (overlapParameters (k := k) j) (chartNumerator (k := k) j i) =
      aeval (overlapParameters (k := k) j) (chartDenominator (k := k) j) *
        algebraMap (ChartRing k j) (OverlapRing k j) (graphChartCoord k m s n j i) := by
  rw [← overlap_chartCoord j i, mul_left_comm, overlap_denominator, mul_one]

private noncomputable def unshiftedNumerator (j : Option (Param m s n))
    (P : (graphChartEval k m s n j).range →ₐ[k] k) (a : k) : MvPolynomial (Param m s n) k :=
  chartDenominator (k := k) j * (weightedCoordinates a - C (graphCutOffset j P a)) +
    graphCutHyperplane j P a

private theorem overlap_weightedCut (j : Option (Param m s n))
    (P : (graphChartEval k m s n j).range →ₐ[k] k) (a : k) :
    aeval (overlapParameters (k := k) j) (unshiftedNumerator j P a) =
      aeval (overlapParameters (k := k) j) (chartDenominator (k := k) j) *
        algebraMap (ChartRing k j) (OverlapRing k j)
          (weightedCut (graphPointForms k m s n j P) cutExponent a) := by
  let R := ChartRing k j
  let S := OverlapRing k j
  let : CommRing R := inferInstance
  let : CommRing S := inferInstance
  let e : MvPolynomial (Param m s n) k →ₐ[k] S :=
    aeval (overlapParameters (k := k) j)
  let δ := e (chartDenominator (k := k) j)
  let sMap : R →+* S := algebraMap R S
  let out (i : DegreeIndex m n) := graphChartOutput k m s n j i
  let z (l : Fin (Fintype.card (Param m s n))) :=
    graphChartCoord k m s n j ((Fintype.equivFin (Param m s n)).symm l)
  let outTerm (i : DegreeIndex m n) :=
    (sMap (out i) - algebraMap k S (P (out i))) * algebraMap k S a ^ curveCode i
  let chartTerm (l : Fin (Fintype.card (Param m s n))) :=
    (sMap (z l) - algebraMap k S (P (z l))) *
      algebraMap k S a ^ cutExponent (m := m) (n := n) (.inr l)
  have hscalar (c : k) : sMap (algebraMap k (graphChartEval k m s n j).range c) =
      algebraMap k S c := (IsScalarTower.algebraMap_apply k R S c).symm
  have hscalar' (c : k) : sMap (algebraMap k R c) = algebraMap k S c := hscalar c
  have eC (c : k) : e (C c) = algebraMap k S c := e.commutes c
  have houtput (i : DegreeIndex m n) :
      e (MvPolynomial.map (Int.castRingHom k) (coord m s n i.val)) = sMap (out i) :=
    overlap_graphOutput j i
  have hcoord (i : Param m s n) :
      e (chartNumerator (k := k) j i) = δ * sMap (graphChartCoord k m s n j i) :=
    overlap_coord_scaled j i
  have houtputs : e (weightedCoordinates a - C (graphCutOffset j P a)) = ∑ i, outTerm i := by
    rw [map_sub, weightedCoordinates, map_sum, graphCutOffset, eC,
      map_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [map_mul, houtput, eC, map_pow, outTerm]
    ring
  have hchart : e (graphCutHyperplane j P a) = δ * ∑ l, chartTerm l := by
    rw [graphCutHyperplane, map_sum, mul_sum]
    apply sum_congr rfl
    intro l _
    simp only [map_mul, map_sub, hcoord, eC, map_pow, chartTerm, z]
    ring
  have hcut : sMap (weightedCut (graphPointForms k m s n j P) cutExponent a) =
      (∑ i, outTerm i) + ∑ l, chartTerm l := by
    rw [weightedCut, Fintype.sum_sum_type, map_add, map_sum, map_sum]
    simp only [map_mul, map_sub, map_pow, hscalar, hscalar', graphPointForms, chartPointForms,
      Sum.elim_inl, Sum.elim_inr, Function.comp_apply, outTerm, chartTerm, out, z, cutExponent]
  change e (unshiftedNumerator j P a) =
    δ * sMap (weightedCut (graphPointForms k m s n j P) cutExponent a)
  rw [unshiftedNumerator, map_add, map_mul, houtputs, hchart, hcut, mul_add]

private theorem totalDegree_unshiftedNumerator_le (hn : 1 ≤ n)
    (j : Option (Param m s n)) (P : (graphChartEval k m s n j).range →ₐ[k] k)
    (a : k) (i : Param m s n) : (unshiftedNumerator j P a).totalDegree ≤ 2 * n := by
  let y (o : Option (Param m s n)) : MvPolynomial (Param m s n) k := o.elim 0 X
  have hy (o : Option (Param m s n)) : (y o).totalDegree ≤ 1 := by
    cases o <;> simp [y]
  have he : aeval y (graphClearedEquation j P a 0 i) = unshiftedNumerator j P a := by
    simp [graphClearedEquation, chartEquation, unshiftedNumerator, aeval_rename,
      Function.comp_def, y, aeval_X_left_apply]
  rw [← he]
  exact (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le hy _).trans
    (totalDegree_graphClearedEquation_le hn j P a 0 i)

/-- A square system on the graph together with its common-denominator numerator
on the overlap with the original parameter chart. -/
private structure GraphCutSystem (k : Type*) [Field k] (j : Option (Param m s n)) where
  cut : Param m s n → ChartRing k j
  numerator : Param m s n → MvPolynomial (Param m s n) k
  overlap : ∀ i, aeval (overlapParameters (k := k) j) (numerator i) =
    aeval (overlapParameters (k := k) j) (chartDenominator (k := k) j) *
      algebraMap (ChartRing k j) (OverlapRing k j) (cut i)

private noncomputable def graphPointCutSystem (j : Option (Param m s n))
    (P : (graphChartEval k m s n j).range →ₐ[k] k) (a : Param m s n → k) :
    GraphCutSystem k j where
  cut := weightedCut (graphPointForms k m s n j P) cutExponent ∘ a
  numerator := unshiftedNumerator j P ∘ a
  overlap i := overlap_weightedCut j P (a i)

private noncomputable def clearedGraphCut (j : Option (Param m s n))
    (N : MvPolynomial (Param m s n) k) (i : Param m s n) (v : k) :
    MvPolynomial (Option (Param m s n)) k :=
  rename some N + X none * rename some (chartNumerator j i - C v * chartDenominator j)

private noncomputable def graphCorrectedJacobian (j : Option (Param m s n))
    (g : GraphCutSystem k j) :
    MvPolynomial (Option (Param m s n)) k :=
  clearedDeformationJacobian (chartDenominator (k := k) j)
    (g.numerator) (chartNumerator (k := k) j)

omit [Fintype (DegreeIndex m n)] in
private theorem totalDegree_graphCorrectedJacobian_le (hn : 1 ≤ n)
    (j : Option (Param m s n)) (g : GraphCutSystem k j)
    (hdegree : ∀ i, (g.numerator i).totalDegree ≤ 2 * n) :
    (graphCorrectedJacobian j g).totalDegree ≤ Fintype.card (Param m s n) * (2 * n + 1) := by
  have hd : (chartDenominator (k := k) j).totalDegree ≤ 1 := by
    cases j <;> simp [chartDenominator]
  have hu (i : Param m s n) : (chartNumerator (k := k) j i).totalDegree ≤ 1 := by
    unfold chartNumerator
    split <;> simp
  have he := totalDegree_clearedDeformationJacobian_le (chartDenominator (k := k) j)
    (g.numerator) (chartNumerator (k := k) j) 1 (2 * n) 1 hd
    hdegree hu
  simpa [graphCorrectedJacobian, max_eq_left (show 2 ≤ 2 * n by omega), add_comm] using he

section ClearDenominator

open Finset

variable {σ A : Type*} [CommSemiring A] [Algebra k A]

/-- Evaluate at numerators with a shared denominator, supplying a power of the
denominator to make each monomial have the prescribed degree. -/
private noncomputable def clearDenominatorEval (F : MvPolynomial σ k) (N : ℕ) (b : A)
    (u : σ → A) : A :=
  ∑ a ∈ F.support, b ^ (N - a.degree) * aeval u (monomial a (F.coeff a))

/-- Clearing denominators commutes with maps of evaluation algebras. -/
private theorem map_clearDenominatorEval {S : Type*} [CommSemiring S] [Algebra k S]
    (φ : A →ₐ[k] S) (F : MvPolynomial σ k) (N : ℕ) (b : A) (u : σ → A) :
    φ (clearDenominatorEval F N b u) = clearDenominatorEval F N (φ b) (φ ∘ u) := by
  simp [clearDenominatorEval, map_sum, comp_aeval_apply, Function.comp_def]

/-- If the supplied numerators are the denominator times the coordinates, the
cleared value is the original evaluation times the corresponding power. -/
private theorem clearDenominatorEval_mul (F : MvPolynomial σ k) (N : ℕ) (hN : F.totalDegree ≤ N)
    (b : A) (x : σ → A) :
    clearDenominatorEval F N b (fun i => b * x i) = b ^ N * aeval x F := by
  rw [clearDenominatorEval]
  conv_rhs => rw [F.as_sum, map_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [aeval_mul_left_monomial, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel ((Finset.le_sup ha : a.degree ≤ F.totalDegree).trans hN)]

end ClearDenominator

/-- A graph-ring polynomial cutting out the boundary and the critical points of
the generic fiber. It uses the unshifted weighted cuts and does not depend on
the displacement. -/
private noncomputable def systemExceptionalPolynomial (j : Option (Param m s n))
    (g : GraphCutSystem k j) :
    Polynomial (graphChartEval k m s n j).range :=
  let W := graphCorrectedJacobian j g
  let B := Polynomial.C (graphChartBoundary (k := k) j)
  B * clearDenominatorEval W W.totalDegree B (fun o => o.elim (B * Polynomial.X)
    (Polynomial.C ∘ parameterRatio (k := k) j))

private noncomputable def polynomialOverlap (j : Option (Param m s n)) :
    Polynomial (ChartRing k j) →ₐ[k] Polynomial (OverlapRing k j) :=
  Polynomial.mapAlgHom (IsScalarTower.toAlgHom k (ChartRing k j) (OverlapRing k j))

omit [Fintype (DegreeIndex m n)] in
private theorem polynomialOverlap_C (j : Option (Param m s n)) (r : ChartRing k j) :
    polynomialOverlap j (Polynomial.C r) = Polynomial.C (algebraMap (ChartRing k j) _ r) := by
  change Polynomial.map (algebraMap (ChartRing k j) (OverlapRing k j)) (Polynomial.C r) = _
  exact Polynomial.map_C _

omit [Fintype (DegreeIndex m n)] in
private theorem overlap_ratio_mul_boundary (j : Option (Param m s n)) (i : Param m s n) :
    algebraMap (ChartRing k j) (OverlapRing k j) (parameterRatio j i) =
      algebraMap (ChartRing k j) (OverlapRing k j) (graphChartBoundary (k := k) j) *
        overlapParameters j i := by
  rw [overlapParameters, mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]

omit [Fintype (DegreeIndex m n)] in
private theorem polynomialOverlap_systemExceptionalPolynomial (j : Option (Param m s n))
    (g : GraphCutSystem k j) :
    let W := graphCorrectedJacobian j g
    let B := Polynomial.C (algebraMap (ChartRing k j) (OverlapRing k j) (graphChartBoundary j))
    polynomialOverlap j (systemExceptionalPolynomial j g) = B ^ (W.totalDegree + 1) *
      aeval (fun o => o.elim Polynomial.X (Polynomial.C ∘ overlapParameters (k := k) j)) W := by
  dsimp only
  let π := polynomialOverlap (k := k) j
  let W := graphCorrectedJacobian j g
  let B : Polynomial (ChartRing k j) := Polynomial.C (graphChartBoundary (k := k) j)
  let u (o : Option (Param m s n)) : Polynomial (ChartRing k j) :=
    o.elim (B * Polynomial.X) (Polynomial.C ∘ parameterRatio (k := k) j)
  let x (o : Option (Param m s n)) : Polynomial (OverlapRing k j) :=
    o.elim Polynomial.X (Polynomial.C ∘ overlapParameters (k := k) j)
  have hB := polynomialOverlap_C j (graphChartBoundary (k := k) j)
  have harg : (fun o => π (u o)) = fun o => π B * x o := by
    funext i
    cases i with
    | none =>
      have hX : π Polynomial.X = Polynomial.X := Polynomial.map_X _
      simp only [Option.elim_none, map_mul, hX, x, u]
    | some i =>
      simp only [Option.elim_some, Function.comp_apply, x, u, π, B, polynomialOverlap_C]
      rw [overlap_ratio_mul_boundary, map_mul]
  rw [← hB]
  change π (B * clearDenominatorEval W W.totalDegree B u) =
    (π B) ^ (W.totalDegree + 1) * aeval x W
  rw [map_mul]
  have hm := map_clearDenominatorEval (A := Polynomial (ChartRing k j))
    (S := Polynomial (OverlapRing k j)) π W W.totalDegree B u
  rw [hm]
  change π B * clearDenominatorEval W W.totalDegree (π B) (fun o => π (u o)) = _
  rw [harg, clearDenominatorEval_mul _ _ le_rfl, ← mul_assoc, ← pow_succ']

private noncomputable def graphOverlapEvaluation {L : Type*} [CommSemiring L] [Algebra k L]
    (j : Option (Param m s n)) (φ : OverlapRing k j →ₐ[k] L) (t : L) :
    Polynomial (ChartRing k j) →ₐ[k] L :=
  (Polynomial.aevalTower φ t).comp (polynomialOverlap j)

omit [Fintype (DegreeIndex m n)] in
private theorem graphOverlapEvaluation_C {L : Type*} [CommSemiring L] [Algebra k L]
    (j : Option (Param m s n)) (φ : OverlapRing k j →ₐ[k] L) (t : L) (r : ChartRing k j) :
    graphOverlapEvaluation j φ t (Polynomial.C r) =
      φ (algebraMap (ChartRing k j) (OverlapRing k j) r) := by
  change Polynomial.aevalTower φ t (polynomialOverlap j (Polynomial.C r)) = _
  rw [polynomialOverlap_C, Polynomial.aevalTower_C]

omit [Fintype (DegreeIndex m n)] in
private theorem graphOverlapEvaluation_X {L : Type*} [CommSemiring L] [Algebra k L]
    (j : Option (Param m s n)) (φ : OverlapRing k j →ₐ[k] L) (t : L) :
    graphOverlapEvaluation j φ t Polynomial.X = t := by
  change Polynomial.aevalTower φ t (Polynomial.map (algebraMap (ChartRing k j) (OverlapRing k j))
    Polynomial.X) = t
  rw [Polynomial.map_X, Polynomial.aevalTower_X]

omit [Fintype (DegreeIndex m n)] in
private theorem graphOverlapEvaluation_exceptional {L : Type*} [CommSemiring L] [Algebra k L]
    (j : Option (Param m s n)) (g : GraphCutSystem k j) (φ : OverlapRing k j →ₐ[k] L) (t : L) :
    let W := graphCorrectedJacobian j g
    let B := graphOverlapEvaluation j φ t (Polynomial.C (graphChartBoundary j))
    graphOverlapEvaluation j φ t (systemExceptionalPolynomial j g) =
      B ^ (W.totalDegree + 1) * aeval (fun o => o.elim t (φ ∘ overlapParameters j)) W := by
  let ψ := Polynomial.aevalTower φ t
  have hr (o : Option (Param m s n)) :
      ψ (o.elim Polynomial.X (Polynomial.C ∘ overlapParameters (k := k) j)) =
        o.elim t (φ ∘ overlapParameters j) := by
    cases o <;> simp [ψ]
  have he := congrArg ψ (polynomialOverlap_systemExceptionalPolynomial j g)
  simp only [map_mul, map_pow, comp_aeval_apply, hr] at he
  simpa only [ψ, Polynomial.aevalTower_C, graphOverlapEvaluation, AlgHom.comp_apply,
    polynomialOverlap_C] using he

private noncomputable def graphRationalDenominator (j : Option (Param m s n))
    (g : GraphCutSystem k j) :
    MvPolynomial (Option (Param m s n)) k :=
  rename some (chartDenominator (k := k) j) ^ ((graphCorrectedJacobian j g).totalDegree + 1)

private noncomputable def graphRationalNumerator (j : Option (Param m s n))
    (g : GraphCutSystem k j) :
    Option (Option (Param m s n)) → MvPolynomial (Option (Param m s n)) k
  | none => graphCorrectedJacobian j g
  | some none => X none * graphRationalDenominator j g
  | some (some i) =>
    (rename some (g.numerator i) +
      X none * rename some (chartNumerator (k := k) j i)) *
        rename some (chartDenominator (k := k) j) ^ (graphCorrectedJacobian j g).totalDegree

/-- A total degree budget for the graph's common denominator and the numerators
of time, the unshifted functions and the exceptional function. -/
@[expose] def graphRationalDegreeBudget (m s n : ℕ) : ℕ :=
  Fintype.card (Param m s n) * (2 * n + 1) + 2 * n + 2

/-- A sufficient strict cardinality threshold for the finite displacement field.
The rational relation is in the original parameters and time. -/
@[expose] def graphDisplacementFieldBudget (m s n : ℕ) : ℕ :=
  let h := Fintype.card (Param m s n)
  rationalRelationDegreeBound (h + 1) (h + 2) (graphRationalDegreeBudget m s n) + 1

omit [Fintype (DegreeIndex m n)] in
private theorem graphRational_degrees_le (hn : 1 ≤ n) (j : Option (Param m s n))
    (g : GraphCutSystem k j)
    (hdegree : ∀ i, (g.numerator i).totalDegree ≤ 2 * n) :
    (graphRationalDenominator j g).totalDegree ≤ graphRationalDegreeBudget m s n ∧
    ∀ o, (graphRationalNumerator j g o).totalDegree ≤ graphRationalDegreeBudget m s n := by
  let W := graphCorrectedJacobian j g
  let δ : MvPolynomial (Option (Param m s n)) k := rename some (chartDenominator (k := k) j)
  have hδ : δ.totalDegree ≤ 1 := by
    apply (totalDegree_rename_le ..).trans
    cases j <;> simp [chartDenominator]
  have hu (i : Param m s n) : (rename some (chartNumerator (k := k) j i)).totalDegree ≤ 1 := by
    apply (totalDegree_rename_le ..).trans
    unfold chartNumerator
    split <;> simp
  have hW : W.totalDegree ≤ Fintype.card (Param m s n) * (2 * n + 1) :=
    totalDegree_graphCorrectedJacobian_le hn j g hdegree
  have hp (r : ℕ) : (δ ^ r).totalDegree ≤ r := by
    exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hδ).trans_eq (mul_one _))
  have hX : (X none : MvPolynomial (Option (Param m s n)) k).totalDegree ≤ 1 := by simp
  have hdenom : (graphRationalDenominator j g).totalDegree ≤ W.totalDegree + 1 :=
    hp _
  refine ⟨hdenom.trans (by unfold graphRationalDegreeBudget; omega), ?_⟩
  rintro (_ | (_ | i))
  · exact hW.trans (by unfold graphRationalDegreeBudget; omega)
  · change (X none * graphRationalDenominator j g).totalDegree ≤ _
    exact ((totalDegree_mul _ _).trans (Nat.add_le_add hX hdenom)).trans
      (by unfold graphRationalDegreeBudget; omega)
  · change ((rename some (g.numerator i) +
      X none * rename some (chartNumerator (k := k) j i)) * δ ^ W.totalDegree).totalDegree ≤ _
    have hN := (totalDegree_rename_le some (g.numerator i)).trans
      (hdegree i)
    have ht := (totalDegree_mul _ _).trans (Nat.add_le_add hX (hu i))
    have hlin := (totalDegree_add _ _).trans (max_le hN (ht.trans (by omega : 1 + 1 ≤ 2 * n)))
    exact ((totalDegree_mul _ _).trans (Nat.add_le_add hlin (hp _))).trans
      (by unfold graphRationalDegreeBudget; omega)

omit [Fintype (DegreeIndex m n)] in
private theorem graphRational_values {L : Type*} [Field L] [Algebra k L]
    (j : Option (Param m s n)) (g : GraphCutSystem k j) (φ : OverlapRing k j →ₐ[k] L) (t : L) :
    let e := aeval (fun o : Option (Param m s n) => o.elim t (φ ∘ overlapParameters j))
    let ρ := graphOverlapEvaluation j φ t
    let D := g.cut
    let f (i : Param m s n) := Polynomial.C (D i) +
      Polynomial.X * Polynomial.C (graphChartCoord k m s n j i)
    let Q := graphRationalDenominator j g
    e Q ≠ 0 ∧ ∀ o : Option (Option (Param m s n)),
      ρ (o.elim (systemExceptionalPolynomial j g) (fun v => v.elim Polynomial.X f)) =
        e (graphRationalNumerator j g o) / e Q := by
  intro e ρ D f Q
  let W := graphCorrectedJacobian j g
  let δ := chartDenominator (k := k) j
  let δ' : MvPolynomial (Option (Param m s n)) k := rename some δ
  let B := Polynomial.C (graphChartBoundary (k := k) j)
  let d := e δ'
  let z := overlapParameters (k := k) j
  have hr (q : MvPolynomial (Param m s n) k) : e (rename some q) = φ (aeval z q) := by
    rw [comp_aeval_apply (f := z) φ]
    simp [e, aeval_rename, Function.comp_def, z]
  have hB : d * ρ B = 1 := by
    change e (rename some δ) * ρ (Polynomial.C _) = 1
    rw [hr, graphOverlapEvaluation_C j φ]
    exact ((map_mul φ ..).symm.trans
      (congrArg φ (overlap_denominator (k := k) j))).trans (map_one φ)
  have hd : d ≠ 0 := fun hz => zero_ne_one (by simpa only [hz, zero_mul] using hB)
  have heQ : e Q = d ^ (W.totalDegree + 1) := by
    change e (δ' ^ (W.totalDegree + 1)) = _
    rw [map_pow]
  have hQ : e Q ≠ 0 := heQ ▸ pow_ne_zero _ hd
  have hfc (i : Param m s n) : e (rename some (g.numerator i)) =
      d * ρ (Polynomial.C (D i)) := by
    rw [hr]
    change φ (aeval z (g.numerator i)) = e (rename some δ) * _
    rw [hr, graphOverlapEvaluation_C j φ, ← map_mul]
    exact congrArg φ (g.overlap i)
  have huc (i : Param m s n) : e (rename some (chartNumerator (k := k) j i)) =
      d * ρ (Polynomial.C (graphChartCoord k m s n j i)) := by
    rw [hr]
    change φ (aeval z (chartNumerator (k := k) j i)) = e (rename some δ) * _
    rw [hr, graphOverlapEvaluation_C j φ, ← map_mul]
    exact congrArg φ (overlap_coord_scaled j i)
  have hx : e (X none) = t := aeval_X _ _
  refine ⟨hQ, ?_⟩
  rintro (_ | (_ | i))
  · apply (eq_div_iff hQ).mpr
    change ρ (systemExceptionalPolynomial j g) * e Q = e W
    rw [graphOverlapEvaluation_exceptional, heQ]
    have hunit : (ρ B * d) ^ (W.totalDegree + 1) = 1 := by
      rw [mul_comm, hB, one_pow]
    rw [mul_pow] at hunit
    calc ρ B ^ (W.totalDegree + 1) * e W * d ^ (W.totalDegree + 1) =
        (ρ B ^ (W.totalDegree + 1) * d ^ (W.totalDegree + 1)) * e W := by ring
      _ = e W := by rw [hunit, one_mul]
  · change ρ Polynomial.X = e (X none * Q) / e Q
    rw [map_mul, hx, mul_div_cancel_right₀ _ hQ, graphOverlapEvaluation_X]
  · apply (eq_div_iff hQ).mpr
    change ρ (f i) * e Q =
      e ((rename some (g.numerator i) +
        X none * rename some (chartNumerator (k := k) j i)) * δ' ^ W.totalDegree)
    have ht : ρ Polynomial.X = t := graphOverlapEvaluation_X j φ t
    simp only [map_add, map_mul, map_pow, hfc, huc, hx, heQ, f, ht, pow_succ]
    change _ = _ * d ^ W.totalDegree
    ring

omit [Fintype (DegreeIndex m n)] in
private theorem graphOverlapEvaluation_eq_ambient {L : Type*} [CommSemiring L] [Algebra k L]
    (j : Option (Param m s n))
    (η : Polynomial (FractionRing (MvPolynomial (Param m s n) k)) →ₐ[k] L) :
    graphOverlapEvaluation j
      ((η.comp Polynomial.CAlgHom).comp (overlapToAmbient (k := k) j)) (η Polynomial.X) =
      η.comp (Polynomial.mapAlgHom (graphChartEval k m s n j).range.val) := by
  apply Polynomial.algHom_ext'
  · ext r
    simp only [AlgHom.comp_apply, Polynomial.CAlgHom_apply, graphOverlapEvaluation_C,
      overlapToAmbient_algebraMap]
    change η (Polynomial.C r.val) =
      η (Polynomial.map (graphChartEval k m s n j).range.val.toRingHom (Polynomial.C r))
    rw [Polynomial.map_C]
    rfl
  · rw [graphOverlapEvaluation_X]
    change η Polynomial.X =
      η (Polynomial.map (graphChartEval k m s n j).range.val.toRingHom Polynomial.X)
    rw [Polynomial.map_X]

omit [Fintype (DegreeIndex m n)] in
private theorem exists_graphExceptional_relation (hn : 1 ≤ n) (j : Option (Param m s n))
    (g : GraphCutSystem k j)
    (hdegree : ∀ i, (g.numerator i).totalDegree ≤ 2 * n)
    (hb : systemExceptionalPolynomial j g ≠ 0) :
    let D := g.cut
    let f (i : Param m s n) := Polynomial.C (D i) +
      Polynomial.X * Polynomial.C (graphChartCoord k m s n j i)
    ∃ q : MvPolynomial (Option (Param m s n)) k, q ≠ 0 ∧
      q.totalDegree + 1 ≤ graphDisplacementFieldBudget m s n ∧
      aeval (fun i => i.elim Polynomial.X f) q ∈ Ideal.span {systemExceptionalPolynomial j g} := by
  intro D f
  let I := Param m s n
  let R := ChartRing k j
  let F := FractionRing (MvPolynomial I k)
  let K := FractionRing (Polynomial F)
  let η := IsScalarTower.toAlgHom k (Polynomial F) K
  let φ : OverlapRing k j →ₐ[k] K :=
    (η.comp Polynomial.CAlgHom).comp (overlapToAmbient (k := k) j)
  let t := η Polynomial.X
  let ρ := graphOverlapEvaluation j φ t
  let e : MvPolynomial (Option I) k →ₐ[k] K :=
    aeval (fun o : Option I => o.elim t (φ ∘ overlapParameters (k := k) j))
  have hρ : Function.Injective ρ := by
    have hr : ρ = η.comp (Polynomial.mapAlgHom (graphChartEval k m s n j).range.val) :=
      graphOverlapEvaluation_eq_ambient j η
    rw [hr]
    exact (IsFractionRing.injective (Polynomial F) K).comp
      (Polynomial.map_injective _ Subtype.val_injective)
  obtain ⟨hQ, hvalues⟩ := graphRational_values j g φ t
  obtain ⟨hqd, hpd⟩ := graphRational_degrees_le hn j g hdegree
  obtain ⟨q, hq, hd, ha⟩ := exists_bounded_relation_mod_span_singleton
    (R := Polynomial R) e ρ hρ (fun i : Option I => i.elim Polynomial.X f) hb
    (graphRationalNumerator j g) (graphRationalDenominator j g)
    (graphRationalDegreeBudget m s n) hQ le_rfl hpd hqd hvalues
  refine ⟨q, hq, ?_, ha⟩
  simpa only [graphDisplacementFieldBudget, graphRationalDegreeBudget, Fintype.card_option,
    I, Nat.add_assoc] using Nat.add_le_add_right hd 1


omit [Fintype (DegreeIndex m n)] in
/-- The chosen exceptional polynomial is nonzero, even in positive
characteristic. The highest time coefficient comes from the chart transition. -/
private theorem systemExceptionalPolynomial_ne_zero (j : Option (Param m s n))
    (g : GraphCutSystem k j) :
    systemExceptionalPolynomial j g ≠ 0 := by
  classical
  let R := ChartRing k j
  let S := OverlapRing k j
  let : CommRing S := inferInstance
  let b := graphChartBoundary (k := k) j
  let z := overlapParameters (k := k) j
  let δ := chartDenominator (k := k) j
  let u := chartNumerator (k := k) j
  let N := g.numerator
  let A := quotientJacobianNumerator z δ N
  let B := quotientJacobianNumerator z δ u
  let J := ((Polynomial.X : Polynomial S) • B.map Polynomial.C + A.map Polynomial.C).det
  have hB : B.det ≠ 0 := by
    have habs : aeval (overlapToAmbient (k := k) j ∘ z) δ ≠ 0 := by
      intro h
      have hz : aeval z δ * algebraMap R S b = 1 := overlap_denominator (k := k) j
      have he : aeval (overlapToAmbient (k := k) j ∘ z) δ *
          overlapToAmbient (k := k) j (algebraMap R S b) = 1 := by
        simpa only [map_mul, comp_aeval_apply, map_one, Function.comp_def] using
          congrArg (overlapToAmbient (k := k) j) hz
      rw [h, zero_mul] at he
      exact zero_ne_one he
    have h := det_quotientJacobianNumerator_chart_ne_zero (overlapToAmbient (k := k) j ∘ z) j habs
    change (quotientJacobianNumerator (overlapToAmbient (k := k) j ∘ z) δ u).det ≠ 0 at h
    rw [← quotientJacobianNumerator_map (overlapToAmbient (k := k) j) z δ u] at h
    change ((overlapToAmbient (k := k) j).mapMatrix B).det ≠ 0 at h
    rw [← (overlapToAmbient (k := k) j).map_det B] at h
    exact fun hz => h (by rw [hz, map_zero])
  have hJ : J ≠ 0 := by
    have he : J.coeff (Fintype.card (Param m s n)) = B.det :=
      Polynomial.coeff_det_X_add_C_card B A
    exact fun h0 => hB (by rw [← he, h0]; rfl)
  have hEval : aeval (fun o : Option (Param m s n) =>
      o.elim Polynomial.X (Polynomial.C ∘ z)) (graphCorrectedJacobian j g) = J := by
    rw [graphCorrectedJacobian, aeval_clearedDeformationJacobian]
    change ((Polynomial.X : Polynomial S) • quotientJacobianNumerator
      (Polynomial.CAlgHom (R := k) (A := S) ∘ z) δ u +
        quotientJacobianNumerator (Polynomial.CAlgHom (R := k) (A := S) ∘ z) δ N).det = J
    rw [← quotientJacobianNumerator_map (Polynomial.CAlgHom (R := k) (A := S)) z δ u,
      ← quotientJacobianNumerator_map (Polynomial.CAlgHom (R := k) (A := S)) z δ N]
    rfl
  intro hz
  have hm := polynomialOverlap_systemExceptionalPolynomial j g
  rw [hz, map_zero] at hm
  change 0 = Polynomial.C (algebraMap R S b) ^ ((graphCorrectedJacobian j g).totalDegree + 1) *
    aeval (fun o : Option (Param m s n) =>
      o.elim Polynomial.X (Polynomial.C ∘ z)) (graphCorrectedJacobian j g) at hm
  rw [hEval] at hm
  have hb : IsUnit (Polynomial.C (algebraMap R S b)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := S) b).map Polynomial.C
  exact hJ ((hb.pow _).mul_right_eq_zero.mp hm.symm)

/-- The finite-parameter generic zeros of the displaced cuts with their original
coordinates, nonsingular cleared equations, and matching graph outputs. -/
abbrev HasNonsingularGraphDisplacement (j : Option (Param m s n))
    (D : Param m s n → (graphChartEval k m s n j).range)
    (G : Param m s n → MvPolynomial (Option (Param m s n)) k) (v : Param m s n → k) : Prop :=
    ∀ (L : Type v) [Field L] [Algebra k L]
      (ρ : Polynomial (graphChartEval k m s n j).range →ₐ[k] L),
      let t := ρ Polynomial.X
      Transcendental k t →
      (∀ i, ρ (Polynomial.C (D i) +
        Polynomial.X * Polynomial.C (graphChartCoord k m s n j i - algebraMap k _ (v i))) = 0) →
      ∃ x : Param m s n → L,
        ρ (Polynomial.C (graphChartBoundary (k := k) j)) ≠ 0 ∧
        (∀ i, aeval (fun o => o.elim t x) (G i) = 0) ∧
        (Matrix.of fun i l => aeval (fun o => o.elim t x)
          (pderiv (some l) (G i))).det ≠ 0 ∧
        (∀ i, aeval x (MvPolynomial.map (Int.castRingHom k) (coord m s n i.val)) =
          ρ (Polynomial.C (graphChartOutput k m s n j i))) ∧
        aeval x (chartDenominator (k := k) j) ≠ 0 ∧
        ∀ i, ρ (Polynomial.C (graphChartCoord k m s n j i)) =
          aeval x (chartNumerator (k := k) j i) / aeval x (chartDenominator (k := k) j)

private abbrev AvoidsGraphExceptional (j : Option (Param m s n))
    (g : GraphCutSystem k j) (v : Param m s n → k) : Prop :=
  ∀ p : Ideal (Polynomial (graphChartEval k m s n j).range),
    p.IsPrime → Transcendental k (Ideal.Quotient.mk p
      (Polynomial.X : Polynomial (graphChartEval k m s n j).range)) →
    (∀ i, Polynomial.C (g.cut i) +
      Polynomial.X * Polynomial.C (graphChartCoord k m s n j i - algebraMap k _ (v i)) ∈ p) →
    systemExceptionalPolynomial j g ∉ p

omit [Fintype (DegreeIndex m n)] in
private theorem nonsingular_of_avoids_graphExceptional (j : Option (Param m s n))
    (g : GraphCutSystem k j) (v : Param m s n → k)
    (hv : AvoidsGraphExceptional j g v) : HasNonsingularGraphDisplacement.{u, v} j g.cut
      (fun i => clearedGraphCut j (g.numerator i) i (v i)) v := by
  intro L _ _ ρ t ht hg
  let R := ChartRing k j
  let S := OverlapRing k j
  let b := graphChartBoundary (k := k) j
  let z := overlapParameters (k := k) j
  let δ := chartDenominator (k := k) j
  let u := chartNumerator (k := k) j
  let N := g.numerator
  let p := RingHom.ker ρ.toRingHom
  have hpker (q : Polynomial R) (hq : q ∈ p) : ρ q = 0 :=
    (RingHom.mem_ker (f := ρ.toRingHom)).mp hq
  let π := Ideal.Quotient.liftₐ (R₁ := k) (A := Polynomial R) (B := L) p ρ hpker
  have ht' : Transcendental k (Ideal.Quotient.mk p (Polynomial.X : Polynomial R)) :=
    fun h => ht (h.algHom π)
  have hgood : ρ (systemExceptionalPolynomial j g) ≠ 0 :=
    hv p (RingHom.ker_isPrime _) ht' hg
  have hboundary : ρ (Polynomial.C b) ≠ 0 := by
    unfold systemExceptionalPolynomial at hgood
    rw [map_mul, mul_ne_zero_iff] at hgood
    exact hgood.1
  let ρC : R →ₐ[k] L := ρ.comp Polynomial.CAlgHom
  have hunit : IsUnit (ρC b) := isUnit_iff_ne_zero.mpr hboundary
  let φ : S →ₐ[k] L := IsLocalization.Away.liftAlgHom b (f := ρC) hunit
  have hφ (r : R) : φ (algebraMap R S r) = ρ (Polynomial.C r) :=
    IsLocalization.Away.lift_eq (S := S) b hunit r
  have hρ : graphOverlapEvaluation j φ t = ρ := by
    apply Polynomial.algHom_ext'
    · ext r
      exact (graphOverlapEvaluation_C j φ t r).trans (hφ r)
    · exact graphOverlapEvaluation_X j φ t
  have hcrit : aeval (fun o => o.elim t (φ ∘ z)) (graphCorrectedJacobian j g) ≠ 0 := by
    rw [← hρ, graphOverlapEvaluation_exceptional] at hgood
    exact (mul_ne_zero_iff.mp hgood).2
  let x := φ ∘ z
  have hEval (q : MvPolynomial (Param m s n) k) : φ (aeval z q) = aeval x q :=
    comp_aeval_apply (f := z) φ q
  have hN (i : Param m s n) : aeval x (N i) =
      aeval x δ *
        ρ (Polynomial.C (g.cut i)) := by
    rw [← hEval, ← hEval, ← hφ, ← map_mul]
    exact congrArg φ (g.overlap i)
  have hu (i : Param m s n) : aeval x (u i) =
      aeval x δ * ρ (Polynomial.C (graphChartCoord k m s n j i)) := by
    rw [← hEval, ← hEval, ← hφ, ← map_mul]
    exact congrArg φ (overlap_coord_scaled j i)
  have hh (i : Param m s n) :
      aeval x (N i) + t * (aeval x (u i) - algebraMap k L (v i) * aeval x δ) = 0 := by
    have hi := hg i
    simp only [map_add, map_mul, map_sub, ← Polynomial.algebraMap_apply, AlgHom.commutes] at hi
    rw [hN, hu]
    linear_combination (aeval x δ) * hi
  have hδ : aeval x δ ≠ 0 := by
    have hz : aeval x δ * ρ (Polynomial.C b) = 1 := by
      rw [← hEval, ← hφ, ← map_mul]
      exact (congrArg φ (overlap_denominator (k := k) j)).trans (map_one φ)
    exact fun hzero => zero_ne_one (by simpa only [hzero, zero_mul] using hz)
  refine ⟨x, hboundary, ?_, ?_, ?_, hδ, ?_⟩
  · intro i
    simpa [clearedGraphCut, N, δ, u,
      aeval_rename, Function.comp_def] using hh i
  · rw [graphCorrectedJacobian, aeval_clearedDeformationJacobian,
      quotientJacobianNumerator_deformation_at_zero x t δ N u v hh, Matrix.det_smul] at hcrit
    exact (mul_ne_zero_iff.mp hcrit).2
  · intro i
    rw [← hEval, ← hφ]
    exact congrArg φ (overlap_graphOutput j i)
  · intro i
    apply (eq_div_iff hδ).mpr
    rw [hu, mul_comm]


omit [Fintype (DegreeIndex m n)] in
/-- Over an infinite constant field, one displacement avoids the boundary and
critical locus on every time-dominant component of the exact weighted cuts. -/
private theorem exists_graph_system_displacement_nonsingular [Infinite k]
    (j : Option (Param m s n)) (g : GraphCutSystem k j) :
    ∃ v : Param m s n → k, HasNonsingularGraphDisplacement.{u, v} j g.cut
      (fun i => clearedGraphCut j (g.numerator i) i (v i)) v := by
  obtain ⟨v, hv⟩ := exists_graph_displacement_avoiding j
    (g.cut)
    (systemExceptionalPolynomial_ne_zero j g)
  exact ⟨v, nonsingular_of_avoids_graphExceptional j g v hv⟩

omit [Fintype (DegreeIndex m n)] in
/-- A finite advice field larger than the explicit rational-relation budget
supplies a displacement avoiding the boundary and critical locus of the graph. -/
private theorem exists_graph_system_displacement_nonsingular_of_card
    {E : Type*} [Field E] [Finite E] (φ : E →+* k) (hn : 1 ≤ n)
    (j : Option (Param m s n)) (g : GraphCutSystem k j)
    (hdegree : ∀ i, (g.numerator i).totalDegree ≤ 2 * n)
    (hcard : graphDisplacementFieldBudget m s n < Nat.card E) :
    ∃ v : Param m s n → E, HasNonsingularGraphDisplacement.{u, v} j g.cut
      (fun i => clearedGraphCut j (g.numerator i) i (φ (v i))) (φ ∘ v) := by
  obtain ⟨q, hq, hdeg, hrel⟩ := exists_graphExceptional_relation hn j g hdegree
    (systemExceptionalPolynomial_ne_zero j g)
  let R := ChartRing k j
  let D := g.cut
  let f (i : Param m s n) := Polynomial.C (D i) +
    Polynomial.X * Polynomial.C (graphChartCoord k m s n j i)
  obtain ⟨v, hv⟩ := exists_displacement_avoiding_of_card (R := Polynomial R)
    ⟨φ, φ.injective⟩ Polynomial.X f q hq (Nat.lt_of_succ_lt (hdeg.trans_lt hcard))
      (le_radical hrel)
  refine ⟨v, nonsingular_of_avoids_graphExceptional j g (φ ∘ v) fun p hp ht hg => ?_⟩
  apply hv p hp ht
  intro i
  have he : f i - Polynomial.X * algebraMap k (Polynomial R) (φ (v i)) =
      Polynomial.C (D i) + Polynomial.X *
        Polynomial.C (graphChartCoord k m s n j i - algebraMap k R (φ (v i))) := by
    dsimp only [f]
    rw [Polynomial.algebraMap_apply, map_sub]
    ring
  exact he.symm ▸ hg i

/-- A graph-ring polynomial cutting out the boundary and the critical points of
the exact weighted cuts, independently of the displacement. -/
noncomputable def graphExceptionalPolynomial (j : Option (Param m s n))
    (P : (graphChartEval k m s n j).range →ₐ[k] k) (a : Param m s n → k) :
    Polynomial (graphChartEval k m s n j).range :=
  systemExceptionalPolynomial j (graphPointCutSystem j P a)

/-- The exceptional polynomial of the exact weighted cuts is nonzero in arbitrary
characteristic. -/
theorem graphExceptionalPolynomial_ne_zero (j : Option (Param m s n))
    (P : (graphChartEval k m s n j).range →ₐ[k] k) (a : Param m s n → k) :
    graphExceptionalPolynomial j P a ≠ 0 :=
  systemExceptionalPolynomial_ne_zero j (graphPointCutSystem j P a)

/-- Nonsingularity of the displaced weighted cuts centered at a chart point. -/
abbrev NonsingularGraphDisplacement (j : Option (Param m s n))
    (P : (graphChartEval k m s n j).range →ₐ[k] k) (a v : Param m s n → k) : Prop :=
  HasNonsingularGraphDisplacement.{u, v} j
    (weightedCut (graphPointForms k m s n j P) cutExponent ∘ a)
    (fun i => graphClearedEquation j P (a i) (v i) i) v

/-- Over an infinite constant field, one displacement avoids the boundary and
critical locus on every time-dominant component of the exact weighted cuts. -/
theorem exists_graph_displacement_nonsingular [Infinite k]
    (j : Option (Param m s n)) (P : (graphChartEval k m s n j).range →ₐ[k] k)
    (a : Param m s n → k) :
    ∃ v : Param m s n → k, NonsingularGraphDisplacement.{u, v} j P a v :=
  exists_graph_system_displacement_nonsingular j (graphPointCutSystem j P a)

/-- A finite field larger than the explicit rational-relation budget supplies a
displacement avoiding the boundary and critical locus of the exact weighted cuts. -/
theorem exists_graph_displacement_nonsingular_of_card
    {E : Type*} [Field E] [Finite E] (φ : E →+* k) (hn : 1 ≤ n)
    (j : Option (Param m s n)) (P : (graphChartEval k m s n j).range →ₐ[k] k)
    (a : Param m s n → k) (hcard : graphDisplacementFieldBudget m s n < Nat.card E) :
    ∃ v : Param m s n → E, NonsingularGraphDisplacement.{u, v} j P a (φ ∘ v) :=
  exists_graph_system_displacement_nonsingular_of_card φ hn j (graphPointCutSystem j P a)
    (fun i => totalDegree_unshiftedNumerator_le hn j P (a i) i) hcard

omit [Fintype (DegreeIndex m n)] in
/-- Extend the scalars of a stored cut row. -/
@[expose] def GraphCutAdvice.map {E I : Type*} [Field E]
    (r : GraphCutAdvice I E) (φ : E →+* k) : GraphCutAdvice I k where
  base := φ r.base
  offset := φ r.offset
  constant := φ r.constant
  linear := φ ∘ r.linear

/-- Extending the coefficients of the cleared polynomial is equivalent to extending
the cut data and the displacement. -/
theorem GraphCutAdvice.map_equation {E : Type*} [Field E]
    (r : GraphCutAdvice (Param m s n) E) (φ : E →+* k)
    (j : Option (Param m s n)) (i : Param m s n) (v : E) :
    MvPolynomial.map φ (r.equation j i v) = (r.map φ).equation j i (φ v) := by
  simp [GraphCutAdvice.equation, map_chartEquation, map_chartDenominator, map_chartNumerator,
    GraphCutAdvice.numerator, GraphCutAdvice.map]

/-- A weighted sum of the graph outputs minus its stored constant, plus the
affine part of the cut in standard chart coordinates. -/
@[expose] noncomputable def GraphCutAdvice.graphCut
    (r : GraphCutAdvice (Param m s n) k) (j : Option (Param m s n)) :
    (graphChartEval k m s n j).range :=
  let R := ↥(graphChartEval k m s n j).range
  (∑ l : DegreeIndex m n,
    graphChartOutput k m s n j l * algebraMap k R r.base ^ curveCode l) -
      algebraMap k R r.offset +
      (algebraMap k R r.constant + ∑ l, algebraMap k R (r.linear l) * graphChartCoord k m s n j l)

/-- Compress target output differences and an arbitrary family of linear chart
hyperplanes into a single cut row, entirely over the field of the supplied data. -/
@[expose] noncomputable def GraphCutAdvice.ofWeightedHyperplanes {b : ℕ}
    (c : DegreeIndex m n → k) (w : Fin b → Param m s n → k) (a : k) :
    GraphCutAdvice (Param m s n) k where
  base := a
  offset := ∑ l : DegreeIndex m n, c l * a ^ curveCode l
  constant := 0
  linear i := ∑ l : Fin b, w l i * a ^ cutExponent (m := m) (n := n) (.inr l)

/-- The compact row represents the exact weighted cut for the supplied chart
hyperplanes after extending coefficients to the geometric field. -/
theorem GraphCutAdvice.graphCut_ofWeightedHyperplanes {E : Type*} [Field E] {b : ℕ}
    (φ : E →+* k) (j : Option (Param m s n))
    (c : DegreeIndex m n → E) (w : Fin b → Param m s n → E) (a : E) :
    (((GraphCutAdvice.ofWeightedHyperplanes c w a).map φ).graphCut j) =
      weightedCut (Sum.elim
        (fun l => graphChartOutput k m s n j l - algebraMap k _ (φ (c l)))
        (fun l => ∑ i, algebraMap k _ (φ (w l i)) * graphChartCoord k m s n j i))
        cutExponent (φ a) := by
  rw [weightedCut, Fintype.sum_sum_type, GraphCutAdvice.graphCut]
  simp only [GraphCutAdvice.map, GraphCutAdvice.ofWeightedHyperplanes, Function.comp_apply,
    Sum.elim_inl, Sum.elim_inr, map_zero, zero_add, map_sum, map_mul, map_pow, cutExponent]
  congr 1
  · rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro l _
    rw [sub_mul]
  · conv_rhs => simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_mul]
    apply sum_congr rfl
    intro l _
    ring

private noncomputable def adviceUnshiftedNumerator
    (r : GraphCutAdvice (Param m s n) k) (j : Option (Param m s n)) :
    MvPolynomial (Param m s n) k :=
  chartDenominator j * (weightedCoordinates r.base - C r.offset) + r.numerator j

private theorem overlap_graphCutAdvice (r : GraphCutAdvice (Param m s n) k)
    (j : Option (Param m s n)) :
    aeval (overlapParameters (k := k) j) (adviceUnshiftedNumerator r j) =
      aeval (overlapParameters (k := k) j) (chartDenominator (k := k) j) *
        algebraMap (ChartRing k j) (OverlapRing k j) (r.graphCut j) := by
  let R := ChartRing k j
  let S := OverlapRing k j
  let : CommRing R := inferInstance
  let : CommRing S := inferInstance
  let e : MvPolynomial (Param m s n) k →ₐ[k] S := aeval (overlapParameters (k := k) j)
  let ι := IsScalarTower.toAlgHom k R S
  let δ := e (chartDenominator (k := k) j)
  have eC (c : k) : e (C c) = algebraMap k S c := e.commutes c
  have hout (l : DegreeIndex m n) :
      e (MvPolynomial.map (Int.castRingHom k) (coord m s n l.val)) =
        ι (graphChartOutput k m s n j l) := overlap_graphOutput j l
  have hcoord (l : Param m s n) :
      e (chartNumerator (k := k) j l) = δ * ι (graphChartCoord k m s n j l) :=
    overlap_coord_scaled j l
  change e (adviceUnshiftedNumerator r j) = δ * ι (r.graphCut j)
  simp only [adviceUnshiftedNumerator, GraphCutAdvice.numerator, GraphCutAdvice.graphCut,
    weightedCoordinates, map_add, map_sub, map_mul, map_sum, map_pow, eC, hout, hcoord]
  change δ * _ + (_ * δ + ∑ l, _ * (δ * _)) = δ * _
  rw [mul_add, mul_add, mul_sum]
  congr 1
  rw [mul_comm (algebraMap k S r.constant)]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [mul_left_comm]
  exact congrArg (fun c => δ * (c * ι (graphChartCoord k m s n j l))) (ι.commutes _).symm

private theorem totalDegree_adviceUnshiftedNumerator_le (hn : 1 ≤ n)
    (r : GraphCutAdvice (Param m s n) k) (j : Option (Param m s n)) (i : Param m s n) :
    (adviceUnshiftedNumerator r j).totalDegree ≤ 2 * n := by
  let y (o : Option (Param m s n)) : MvPolynomial (Param m s n) k := o.elim 0 X
  have hy (o : Option (Param m s n)) : (y o).totalDegree ≤ 1 := by
    cases o <;> simp [y]
  have he : aeval y (r.equation j i 0) = adviceUnshiftedNumerator r j := by
    simp [GraphCutAdvice.equation, chartEquation, adviceUnshiftedNumerator, aeval_rename,
      Function.comp_def, y, aeval_X_left_apply]
  rw [← he]
  exact (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le hy _).trans
    (r.totalDegree_equation_le hn j i 0)

private noncomputable def graphAdviceCutSystem (j : Option (Param m s n))
    (r : Param m s n → GraphCutAdvice (Param m s n) k) : GraphCutSystem k j where
  cut i := (r i).graphCut j
  numerator i := adviceUnshiftedNumerator (r i) j
  overlap i := overlap_graphCutAdvice (r i) j

/-- Over the prescribed finite field, a single displacement avoids the boundary
and critical locus for arbitrary chart-affine compressed cut rows. -/
theorem exists_graph_advice_displacement_nonsingular_of_card
    {E : Type*} [Field E] [Finite E] (φ : E →+* k) (hn : 1 ≤ n)
    (j : Option (Param m s n)) (r : Param m s n → GraphCutAdvice (Param m s n) E)
    (hcard : graphDisplacementFieldBudget m s n < Nat.card E) :
    ∃ v : Param m s n → E, HasNonsingularGraphDisplacement.{u, v} j
      (fun i => ((r i).map φ).graphCut j)
      (fun i => ((r i).map φ).equation j i (φ (v i))) (φ ∘ v) :=
  exists_graph_system_displacement_nonsingular_of_card φ hn j
    (graphAdviceCutSystem j (fun i => (r i).map φ))
    (fun i => totalDegree_adviceUnshiftedNumerator_le hn ((r i).map φ) j i) hcard

/-- Small-field chart-affine cut rows with a finite special intersection give a
curve through any chosen point of that intersection. The same field supplies
a displacement at which the cleared equations are generically nonsingular. -/
theorem exists_dominant_graph_advice_curve_nonsingular_of_card
    {E : Type*} [Field E] [Finite E] (φ : E →+* k) (hn : 1 ≤ n)
    (j : Option (Param m s n)) (P : (graphChartEval k m s n j).range →ₐ[k] k)
    (r : Param m s n → GraphCutAdvice (Param m s n) E)
    (hcard : graphDisplacementFieldBudget m s n < Nat.card E)
    (hP : ∀ i, P (((r i).map φ).graphCut j) = 0)
    (hfin : Module.Finite k ((graphChartEval k m s n j).range ⧸
      span (Set.range (fun i => ((r i).map φ).graphCut j)))) :
    let R := ↥(graphChartEval k m s n j).range
    let D := fun i => ((r i).map φ).graphCut j
    ∃ v : Param m s n → E, HasNonsingularGraphDisplacement.{u, v} j D
      (fun i => ((r i).map φ).equation j i (φ (v i))) (φ ∘ v) ∧
      Polynomial.HasDominantCurve k (fun i => Polynomial.C (D i) + Polynomial.X *
        Polynomial.C (graphChartCoord k m s n j i - algebraMap k R (φ (v i))))
        (RingHom.ker P.toRingHom) := by
  obtain ⟨v, hv⟩ := exists_graph_advice_displacement_nonsingular_of_card φ hn j r hcard
  exact ⟨v, hv, hasDominantCurve_of_finite_graph_cuts j P _ (φ ∘ v) hP hfin⟩

/-- A finite special intersection of fixed weighted cuts admits a time-dominant
component through the graph point with a nonsingular displacement in the given
finite advice field. -/
theorem exists_dominant_graph_curve_nonsingular_of_card
    {E : Type*} [Field E] [Finite E] (φ : E →+* k) (hn : 1 ≤ n)
    (j : Option (Param m s n)) (P : (graphChartEval k m s n j).range →ₐ[k] k)
    (a : Param m s n → k) (hcard : graphDisplacementFieldBudget m s n < Nat.card E)
    (hfin : Module.Finite k ((graphChartEval k m s n j).range ⧸
      span (Set.range (weightedCut (graphPointForms k m s n j P) cutExponent ∘ a)))) :
    let R := ↥(graphChartEval k m s n j).range
    let D := weightedCut (graphPointForms k m s n j P) cutExponent ∘ a
    ∃ v : Param m s n → E, NonsingularGraphDisplacement.{u, v} j P a (φ ∘ v) ∧
      Polynomial.HasDominantCurve k (fun i => Polynomial.C (D i) + Polynomial.X *
        Polynomial.C (graphChartCoord k m s n j i - algebraMap k R (φ (v i))))
        (RingHom.ker P.toRingHom) := by
  obtain ⟨v, hv⟩ := exists_graph_displacement_nonsingular_of_card φ hn j P a hcard
  exact ⟨v, hv, hasDominantCurve_of_finite_graph_weightedCuts j P a (φ ∘ v) hfin⟩

omit [Fintype (DegreeIndex m n)] in
private theorem graph_eval_mem_adjoin {L : Type*} [Field L] [Algebra k L]
    (j : Option (Param m s n)) (ρ : Polynomial (graphChartEval k m s n j).range →ₐ[k] L)
    (x : Param m s n → L)
    (hout : ∀ i, aeval x (MvPolynomial.map (Int.castRingHom k) (coord m s n i.val)) =
      ρ (Polynomial.C (graphChartOutput k m s n j i)))
    (hcoord : ∀ i, ρ (Polynomial.C (graphChartCoord k m s n j i)) =
      aeval x (chartNumerator (k := k) j i) / aeval x (chartDenominator (k := k) j))
    (f : Polynomial (graphChartEval k m s n j).range) :
    ρ f ∈ IntermediateField.adjoin k
      (Set.range (fun o : Option (Param m s n) => o.elim (ρ Polynomial.X) x)) := by
  let R := ChartRing k j
  let t := ρ Polynomial.X
  let z (o : Option (Param m s n)) := o.elim t x
  let E := IntermediateField.adjoin k (Set.range z)
  have hx (i : Param m s n) : x i ∈ E := IntermediateField.subset_adjoin k _ ⟨some i, rfl⟩
  have ht : t ∈ E := IntermediateField.subset_adjoin k _ ⟨none, rfl⟩
  have heval (q : MvPolynomial (Param m s n) k) : aeval x q ∈ E := by
    let xE (i : Param m s n) : E := ⟨x i, hx i⟩
    change aeval (fun i => E.val (xE i)) q ∈ E
    rw [← comp_aeval_apply (f := xE) E.val]
    exact (aeval xE q).property
  have hbase (r : R) : ρ (Polynomial.C r) ∈ E := by
    let c : R →ₐ[k] L := ρ.comp Polynomial.CAlgHom
    have hg : (⊤ : Subalgebra k R) ≤ E.toSubalgebra.comap c := by
      rw [← adjoin_graphChart_coordinates k m s n j, Algebra.adjoin_le_iff]
      rintro _ ⟨i | i, rfl⟩
      · change ρ (Polynomial.C (graphChartOutput k m s n j i)) ∈ E
        rw [← hout]
        exact heval _
      · change ρ (Polynomial.C (graphChartCoord k m s n j i)) ∈ E
        rw [hcoord]
        exact E.div_mem (heval _) (heval _)
    exact hg (show r ∈ (⊤ : Subalgebra k R) by simp)
  change ρ f ∈ E
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add]
    exact E.add_mem hf hg
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact E.mul_mem (hbase r) (pow_mem ht n)

omit [Fintype (DegreeIndex m n)] in
/-- Every polynomial relation on a component specializing to a rational point at
time zero also holds at that point. -/
theorem center_relations_of_component {R I : Type*} [CommRing R] [Algebra k R]
    (P : R →ₐ[k] k) (p : Ideal (Polynomial R))
    (hp : p ≤ (RingHom.ker P.toRingHom).comap Polynomial.constantCoeff) (Y : I → R) :
    let A := Polynomial R ⧸ p
    let K := FractionRing A
    let ρ := (IsScalarTower.toAlgHom k A K).comp (Ideal.Quotient.mkₐ k p)
    ∀ q : MvPolynomial (Option I) k,
      aeval (fun o => o.elim (ρ Polynomial.X) (ρ ∘ Polynomial.C ∘ Y)) q = 0 →
      eval (fun o => o.elim 0 (P ∘ Y)) q = 0 := by
  intro A K ρ
  let c₀ := P.comp ((Polynomial.aeval (R := R) (0 : R)).restrictScalars k)
  have hc₀ (f : Polynomial R) : c₀ f = P (Polynomial.constantCoeff f) :=
    congrArg P (Polynomial.coeff_zero_eq_eval_zero f).symm
  let c := Ideal.Quotient.liftₐ p c₀ (fun f hf => (hc₀ f).trans (hp hf))
  let y (o : Option I) : A := Ideal.Quotient.mk p (o.elim Polynomial.X (Polynomial.C ∘ Y))
  have hK : (fun i => IsScalarTower.toAlgHom k A K (y i)) =
      (fun o => o.elim ((IsScalarTower.toAlgHom k A K) (Ideal.Quotient.mk p Polynomial.X))
        (fun i => (IsScalarTower.toAlgHom k A K) (Ideal.Quotient.mk p (Polynomial.C (Y i))))) := by
    funext i
    cases i <;> rfl
  have hc : (fun i => c (y i)) = fun o => o.elim 0 (P ∘ Y) := by
    have h (f : Polynomial R) : c (Ideal.Quotient.mk p f) = P (Polynomial.constantCoeff f) :=
      (Ideal.Quotient.lift_mk p _ _).trans (hc₀ f)
    funext i
    cases i with
    | none =>
      change c (Ideal.Quotient.mk p Polynomial.X) = 0
      exact (h Polynomial.X).trans (by simp)
    | some i =>
      change c (Ideal.Quotient.mk p (Polynomial.C (Y i))) = P (Y i)
      exact (h (Polynomial.C (Y i))).trans (by simp)
  intro q hq
  have hy : aeval y q = 0 := by
    apply IsFractionRing.injective A K
    rw [map_zero]
    exact (comp_aeval_apply (f := y) (IsScalarTower.toAlgHom k A K) q).trans (hK.symm ▸ hq)
  change aeval _ q = 0
  rw [← hc, ← comp_aeval_apply (f := y) c, hy, map_zero]

/-- Through the given rational graph point, the compressed cuts and a constant
displacement give a time-dominant curve with nonsingular cleared equations at
its generic point. Time and the original parameters generate the function field.
Its output functions are the original table coefficients. -/
theorem exists_compressed_graph_curve_nonsingular [Infinite k]
    (j : Option (Param m s n)) (P : (graphChartEval k m s n j).range →ₐ[k] k) :
    let R := ↥(graphChartEval k m s n j).range
    letI : CommRing (Polynomial R) := inferInstance
    ∃ (a v : Param m s n → k),
      let D := weightedCut (graphPointForms k m s n j P) cutExponent ∘ a
      let g (i : Param m s n) := Polynomial.C (D i) + Polynomial.X *
        Polynomial.C (graphChartCoord k m s n j i - algebraMap k R (v i))
      Module.Finite k (R ⧸ span (Set.range D)) ∧
        ∃ (p : Ideal (Polynomial R)) (hp : p ∈ (span (Set.range g)).minimalPrimes),
          letI : p.IsPrime := hp.isPrime
          let A := Polynomial R ⧸ p
          let K := FractionRing A
          let ρ := (IsScalarTower.toAlgHom k A K).comp (Ideal.Quotient.mkₐ k p)
          let t := ρ Polynomial.X
          p < (RingHom.ker P.toRingHom).comap Polynomial.constantCoeff ∧
          Transcendental k (Ideal.Quotient.mk p (Polynomial.X : Polynomial R)) ∧
          Algebra.trdeg k A = 1 ∧
          ∃ x : Param m s n → K,
            ρ (Polynomial.C (graphChartBoundary (k := k) j)) ≠ 0 ∧
            (∀ i, aeval (fun o => o.elim t x) (graphClearedEquation j P (a i) (v i) i) = 0) ∧
            (Matrix.of fun i l => aeval (fun o => o.elim t x)
              (pderiv (some l) (graphClearedEquation j P (a i) (v i) i))).det ≠ 0 ∧
            (∀ i, aeval x (MvPolynomial.map (Int.castRingHom k) (coord m s n i.val)) =
              ρ (Polynomial.C (graphChartOutput k m s n j i))) ∧
            IntermediateField.adjoin k
              (Set.range (fun o : Option (Param m s n) => o.elim t x)) = ⊤ ∧
            ∀ q : MvPolynomial (Option (DegreeIndex m n)) k,
              aeval (fun o => o.elim t (fun i =>
                aeval x (MvPolynomial.map (Int.castRingHom k) (coord m s n i.val)))) q = 0 →
              eval (fun o => o.elim 0 (fun i => P (graphChartOutput k m s n j i))) q = 0 := by
  obtain ⟨a, hfin, _⟩ := hasCompressedGraphCurve_of_infinite k m s n j P (fun _ => 0)
  obtain ⟨v, hv⟩ := exists_graph_displacement_nonsingular j P a
  obtain ⟨p, hp, hpm, ht, hdim⟩ := hasDominantCurve_of_finite_graph_weightedCuts j P a v hfin
  let : p.IsPrime := hp.isPrime
  let A := Polynomial (graphChartEval k m s n j).range ⧸ p
  let K := FractionRing A
  let ρ := (IsScalarTower.toAlgHom k A K).comp (Ideal.Quotient.mkₐ k p)
  have ht' : Transcendental k (ρ Polynomial.X) :=
    fun h => ht ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom k A K)
      (IsFractionRing.injective A K)).mp h)
  have hz (i : Param m s n) : ρ (Polynomial.C
      (weightedCut (graphPointForms k m s n j P) cutExponent (a i)) +
      Polynomial.X * Polynomial.C (graphChartCoord k m s n j i - algebraMap k _ (v i))) = 0 := by
    have hi := hp.1.2 (subset_span (Set.mem_range_self i))
    change IsScalarTower.toAlgHom k A K (Ideal.Quotient.mk p _) = 0
    exact (congrArg (IsScalarTower.toAlgHom k A K)
      (Ideal.Quotient.eq_zero_iff_mem.mpr hi)).trans (map_zero _)
  obtain ⟨x, hb, he, hJ, hout, _, hcoord⟩ := hv K ρ ht' hz
  refine ⟨a, v, hfin, p, hp, hpm, ht, hdim, x, hb, he, hJ, hout, ?_, ?_⟩
  · let w (o : Option (Param m s n)) := o.elim (ρ Polynomial.X) x
    change IntermediateField.adjoin k (Set.range w) = ⊤
    apply top_unique
    intro r _
    obtain ⟨a₀, b₀, _, rfl⟩ := IsFractionRing.div_surjective A r
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a₀
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b₀
    have hm (q) : ρ q ∈ IntermediateField.adjoin k (Set.range w) :=
      graph_eval_mem_adjoin j ρ x hout hcoord q
    change ρ f / ρ g ∈ IntermediateField.adjoin k (Set.range w)
    exact (IntermediateField.adjoin k (Set.range w)).div_mem (hm f) (hm g)
  · have ey : (fun o : Option (DegreeIndex m n) => o.elim (ρ Polynomial.X) (fun i =>
          aeval x (MvPolynomial.map (Int.castRingHom k) (coord m s n i.val)))) =
        fun o => o.elim (ρ Polynomial.X) (ρ ∘ Polynomial.C ∘ graphChartOutput k m s n j) := by
      funext i
      cases i with
      | none => rfl
      | some i => exact hout i
    intro q hq
    rw [ey] at hq
    exact center_relations_of_component P p hpm.le (graphChartOutput k m s n j) q hq

end Cslib.Circuits.Arithmetic.ParseTable
