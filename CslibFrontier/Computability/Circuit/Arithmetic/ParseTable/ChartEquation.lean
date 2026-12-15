/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CurveCuts
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Cleared equations for the deformed parse-table graph

Section 17 of [OpenAI2026HamiltonianPermanent] clears a common affine denominator in
each cut. The resulting polynomial can be evaluated by one table evaluation even at
a zero of the denominator. Its total degree counts the deformation parameter too.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Finset MvPolynomial

variable {K : Type*} [Field K] {m s n : ℕ} [Fintype (DegreeIndex m n)]

/-- The output part of a cut in the original parameter variables, before subtracting
the stored offset at the target point. -/
@[expose] noncomputable def weightedCoordinates (a : K) : MvPolynomial (Param m s n) K :=
  ∑ v : DegreeIndex m n, (coord m s n v.val).map (Int.castRingHom K) * C (a ^ curveCode v)

/-- The common-denominator equation. Here `l` is the affine numerator of the combined
chart hyperplanes, `u / δ` is the chart coordinate being deformed and `none` denotes time. -/
@[expose] noncomputable def chartEquation (a offset v : K) (δ l u : MvPolynomial (Param m s n) K) :
    MvPolynomial (Option (Param m s n)) K :=
  rename some (δ * (weightedCoordinates a - C offset) + l) +
    X none * rename some (u - C v * δ)

private theorem map_weightedCoordinates {L : Type*} [Field L] (φ : K →+* L) (a : K) :
    map φ (weightedCoordinates (m := m) (s := s) (n := n) a) = weightedCoordinates (φ a) := by
  simp only [weightedCoordinates, map_sum, map_mul, map_C, map_pow]
  apply sum_congr rfl
  intro i _
  rw [MvPolynomial.map_map, Subsingleton.elim (φ.comp (Int.castRingHom K)) (Int.castRingHom L)]

/-- Extending the coefficient field only extends the scalar and affine data of a cleared
equation. The parse-table part is defined by integral polynomials. -/
theorem map_chartEquation {L : Type*} [Field L] (φ : K →+* L) (a offset v : K)
    (δ l u : MvPolynomial (Param m s n) K) :
    map φ (chartEquation a offset v δ l u) =
      chartEquation (φ a) (φ offset) (φ v) (map φ δ) (map φ l) (map φ u) := by
  simp [chartEquation, map_rename, map_weightedCoordinates]

private theorem eval_weightedCoordinates (a : K) (x : Param m s n → K) :
    eval x (weightedCoordinates a) =
      eval₂Hom (spec x) (fun j : Fin m => a ^ ((n + 1) ^ (j : ℕ)))
        (table m s n n (Fin.last s)) := by
  rw [eval_table_curveCode]
  simp [weightedCoordinates, eval_map, spec]

/-- The division-free evaluator uses the same scalar table specialization everywhere. -/
theorem eval_chartEquation (a offset v t : K) (δ l u : MvPolynomial (Param m s n) K)
    (x : Param m s n → K) :
    eval (fun i => i.elim t x) (chartEquation a offset v δ l u) =
      eval x δ * (eval₂Hom (spec x) (fun j : Fin m => a ^ ((n + 1) ^ (j : ℕ)))
        (table m s n n (Fin.last s)) - offset) + eval x l +
          t * (eval x u - v * eval x δ) := by
  simp [chartEquation, eval_rename, Function.comp_def, eval_weightedCoordinates]

/-- On the finite-parameter chart, clearing the denominator preserves precisely
the zeros of the original deformed equation. -/
theorem chartEquation_zero_iff (a offset v t : K) (δ l u : MvPolynomial (Param m s n) K)
    (x : Param m s n → K) (hδ : eval x δ ≠ 0) :
    eval (fun i => i.elim t x) (chartEquation a offset v δ l u) = 0 ↔
      eval x (weightedCoordinates a) - offset + eval x l / eval x δ +
        t * (eval x u / eval x δ - v) = 0 := by
  rw [eval_chartEquation, ← eval_weightedCoordinates]
  field_simp
  constructor <;> intro h <;> linear_combination h

/-- A cleared equation has total degree at most one more than the table coordinate
degree bound (and at least two degrees of allowance for the deformation term). -/
theorem totalDegree_chartEquation_le (hn : 1 ≤ n) (a offset v : K)
    (δ l u : MvPolynomial (Param m s n) K) (hδ : δ.totalDegree ≤ 1)
    (hl : l.totalDegree ≤ 1) (hu : u.totalDegree ≤ 1) :
    (chartEquation a offset v δ l u).totalDegree ≤ 2 * n := by
  have hw : (weightedCoordinates (m := m) (s := s) (n := n) a).totalDegree ≤ 2 * n - 1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, Nat.add_zero]
      exact (totalDegree_map_le ..).trans (totalDegree_coord_le hn _))
  have ha := (totalDegree_mul δ _).trans
    (Nat.add_le_add hδ ((totalDegree_sub_C_le _ offset).trans hw))
  have hb : (C v * δ).totalDegree ≤ 1 := (totalDegree_mul _ _).trans (by simpa using hδ)
  have hc := (totalDegree_sub u (C v * δ)).trans (max_le hu hb)
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (totalDegree_rename_le ..).trans
      ((totalDegree_add _ _).trans (max_le (by omega) (by omega)))
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_X_le _) <|
      (totalDegree_rename_le ..).trans hc).trans (by omega))

/-- On the finite-parameter chart the Jacobian of the deformed equations is monic in
time. The cut functions may be rational functions and the field may have any characteristic. -/
theorem monic_deformed_jacobian {F I : Type*} [Field F] [Algebra K F] [Fintype I] [DecidableEq I]
    (deriv : I → Derivation K F F) (z D : I → F) (v : I → K)
    (hz : ∀ i j, deriv j (z i) = if i = j then 1 else 0) :
    (Matrix.det (fun i j => PolynomialModule.equivPolynomialSelf
      ((deriv j).mapCoeffs (Polynomial.C (D i) + Polynomial.monomial 1
        (z i - algebraMap K F (v i)))))).Monic := by
  let J : Matrix I I F := fun i j => deriv j (D i)
  have hneg (i j : I) : (-J) i j = -(deriv j (D i)) := rfl
  convert (-J).charpoly_monic using 2
  change Matrix.det _ = Matrix.det _
  congr 1
  ext i j : 1
  by_cases h : i = j
  · subst j
    simp [hneg, hz, Polynomial.monomial_one_one_eq_X, add_comm]
  · simp [hneg, hz, h]

/-- At a common zero, clearing a common denominator multiplies each Jacobian row by
the value of that denominator. This works over extension fields and for a selected
square set of coordinates among all variables. -/
theorem det_jacobian_mul_at_zero {I σ L : Type*} [Fintype I] [DecidableEq I] [Field L]
    (e : K →+* L) (x : σ → L) (j : I → σ) (D : I → MvPolynomial σ K)
    (δ : MvPolynomial σ K) (hD : ∀ i, eval₂Hom e x (D i) = 0) :
    Matrix.det (fun i k => eval₂Hom e x (pderiv (j k) (δ * D i))) =
      eval₂Hom e x δ ^ Fintype.card I *
        Matrix.det (fun i k => eval₂Hom e x (pderiv (j k) (D i))) := by
  let J : Matrix I I L := fun i k => eval₂Hom e x (pderiv (j k) (D i))
  refine Eq.trans ?_ (Matrix.det_smul J (eval₂Hom e x δ))
  congr 1
  ext i k : 1
  change eval₂Hom e x (pderiv (j k) (δ * D i)) =
    eval₂Hom e x δ * eval₂Hom e x (pderiv (j k) (D i))
  simp only [pderiv_mul, map_add, map_mul, hD, mul_zero, zero_add]

end Cslib.Circuits.Arithmetic.ParseTable
