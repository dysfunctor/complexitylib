/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.DualPolar.IntersectionArray
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# The symplectic dual polar graph `C_2(2)`

The space `𝔽₂⁴` with the symplectic form `ω(x, y) = x₀ y₁ + x₁ y₀ + x₂ y₃ + x₃ y₂` has `15`
Lagrangian subspaces, the sets `S` with `S = S^⊥`; these are its maximal totally isotropic
subspaces, each a plane of `4` vectors. The dual polar graph `C_2(2)` has them as vertices, two
being adjacent when they meet in a line [BrouwerCohenNeumaier1989].

This file lists the Lagrangian subspaces as `Cslib.DualPolar.lagrangian : Fin 15 → Finset _`,
proves that the list is exhaustive and without repetition, and defines the graph on `Fin 15`. The
graph is strongly regular with parameters `(15, 6, 1, 3)`, and the minimal polynomial of its
adjacency matrix is `(X - 6) (X - 1) (X + 3) = ∏_{j ≤ 2} (X - θ_j)` for the eigenvalues
`θ_j = Cslib.DualPolar.eigenvalue 2 2 2 j` of the dual polar array with `m = 2`, `q = 2`,
`s = q ^ e = 2`, matching the dual polar eigenvalue formula [BrouwerCohenNeumaier1989].

## Main definitions

* `Cslib.DualPolar.symplecticForm`, `Cslib.DualPolar.IsLagrangian`: the form `ω` and the
  predicate `S = S^⊥`.
* `Cslib.DualPolar.lagrangian`: the `15` Lagrangian subspaces.
* `Cslib.DualPolar.symplecticTwoTwo`: the graph `C_2(2)` on `Fin 15`.

## Main results

* `Cslib.DualPolar.isLagrangian_iff_mem_range`, `Cslib.DualPolar.lagrangian_injective`: `lagrangian`
  enumerates the Lagrangian subspaces, each once.
* `Cslib.DualPolar.isSRGWith_symplecticTwoTwo`: `C_2(2)` is strongly regular with parameters
  `(15, 6, 1, 3)`.
* `Cslib.DualPolar.adjMatrix_symplecticTwoTwo_cubic`: `(A - 6) (A - 1) (A + 3) = 0` for the
  adjacency matrix `A` over any commutative ring.
* `Cslib.DualPolar.minpoly_adjMatrix_symplecticTwoTwo`: the minimal polynomial of `A` over `ℚ` is
  `∏_{j ≤ 2} (X - θ_j)`.

## References

* [A. E. Brouwer, A. M. Cohen, A. Neumaier, *Distance-Regular Graphs*][BrouwerCohenNeumaier1989]
-/

public section

namespace Cslib.DualPolar

open Finset Polynomial SimpleGraph

/-- The symplectic form `ω(x, y) = x₀ y₁ + x₁ y₀ + x₂ y₃ + x₃ y₂` on `𝔽₂⁴`. -/
@[expose] def symplecticForm (x y : Fin 4 → ZMod 2) : ZMod 2 :=
  x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2

/-- A set `S` of vectors of `𝔽₂⁴` is Lagrangian when it is its own orthogonal complement for the
symplectic form: `x ∈ S` exactly when `ω(x, y) = 0` for all `y ∈ S`. Such an `S` is a totally
isotropic subspace contained in no larger one. -/
@[expose] def IsLagrangian (S : Finset (Fin 4 → ZMod 2)) : Prop :=
  ∀ x, x ∈ S ↔ ∀ y ∈ S, symplecticForm x y = 0

instance : DecidablePred IsLagrangian := fun S =>
  inferInstanceAs (Decidable (∀ x, x ∈ S ↔ ∀ y ∈ S, symplecticForm x y = 0))

/-- The plane `{0, u, v, u + v}` spanned by `u` and `v`. -/
private def plane (u v : Fin 4 → ZMod 2) : Finset (Fin 4 → ZMod 2) := {0, u, v, u + v}

/-- The `15` Lagrangian subspaces of `𝔽₂⁴`, each given by two spanning vectors. -/
def lagrangian : Fin 15 → Finset (Fin 4 → ZMod 2) :=
  ![plane ![0, 0, 0, 1] ![0, 1, 0, 0], plane ![0, 0, 0, 1] ![1, 0, 0, 0],
    plane ![0, 0, 0, 1] ![1, 1, 0, 0], plane ![0, 0, 1, 0] ![0, 1, 0, 0],
    plane ![0, 0, 1, 0] ![1, 0, 0, 0], plane ![0, 0, 1, 0] ![1, 1, 0, 0],
    plane ![0, 0, 1, 1] ![0, 1, 0, 0], plane ![0, 0, 1, 1] ![1, 0, 0, 0],
    plane ![0, 0, 1, 1] ![1, 1, 0, 0], plane ![0, 1, 0, 1] ![1, 0, 1, 0],
    plane ![0, 1, 0, 1] ![1, 0, 1, 1], plane ![0, 1, 1, 0] ![1, 0, 0, 1],
    plane ![0, 1, 1, 0] ![1, 0, 1, 1], plane ![0, 1, 1, 1] ![1, 0, 0, 1],
    plane ![0, 1, 1, 1] ![1, 0, 1, 0]]

private lemma isLagrangian_lagrangian : ∀ i, IsLagrangian (lagrangian i) := by
  decide +kernel

/-- The list `lagrangian` has no repetition. -/
theorem lagrangian_injective : Function.Injective lagrangian := by
  decide +kernel

/-- Two distinct nonzero orthogonal vectors lie in a listed plane, which is their orthogonal
complement. -/
private lemma exists_lagrangian_eq_orthogonal : ∀ u v : Fin 4 → ZMod 2,
    u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ symplecticForm u v = 0 →
      ∃ i, ∀ x, x ∈ lagrangian i ↔ symplecticForm x u = 0 ∧ symplecticForm x v = 0 := by
  decide +kernel

private lemma exists_ne_ne_symplecticForm_eq_zero :
    ∀ u : Fin 4 → ZMod 2, ∃ w, w ≠ 0 ∧ w ≠ u ∧ symplecticForm w u = 0 := by
  decide +kernel

/-- The Lagrangian subspaces of `𝔽₂⁴` are exactly the `15` sets `lagrangian i`. -/
theorem isLagrangian_iff_mem_range {S : Finset (Fin 4 → ZMod 2)} :
    IsLagrangian S ↔ S ∈ Set.range lagrangian := by
  refine ⟨fun hS => ?_, ?_⟩
  · have hmem : ∀ x, (∀ y ∈ S, symplecticForm x y = 0) → x ∈ S := fun x hx => (hS x).mpr hx
    have hiso : ∀ x ∈ S, ∀ y ∈ S, symplecticForm x y = 0 := fun x hx => (hS x).mp hx
    have hex : ∀ u ∈ S, ∃ v ∈ S, v ≠ 0 ∧ v ≠ u := by
      intro u hu
      obtain ⟨w, hw0, hwu, hw⟩ := exists_ne_ne_symplecticForm_eq_zero u
      by_contra! hcon
      have hwS : w ∈ S := hmem w fun y hy => by
        by_cases hy0 : y = 0
        · simp [hy0, symplecticForm]
        · rw [hcon y hy hy0]
          exact hw
      exact hwu (hcon w hwS hw0)
    obtain ⟨u, hu, hu0, -⟩ := hex 0 (hmem 0 fun y _ => by simp [symplecticForm])
    obtain ⟨v, hv, hv0, hvu⟩ := hex u hu
    obtain ⟨i, hi⟩ := exists_lagrangian_eq_orthogonal u v ⟨hu0, hv0, hvu.symm, hiso u hu v hv⟩
    have hsub : ∀ x ∈ S, x ∈ lagrangian i := fun x hx => (hi x).mpr ⟨hiso x hx u hu, hiso x hx v hv⟩
    exact ⟨i, Finset.ext fun x => ⟨fun hx => hmem x fun y hy =>
      (isLagrangian_lagrangian i x).mp hx y (hsub y hy), hsub x⟩⟩
  · rintro ⟨i, rfl⟩
    exact isLagrangian_lagrangian i

/-- The symplectic dual polar graph `C_2(2)`: the vertices are the `15` Lagrangian subspaces of
`𝔽₂⁴`, two being adjacent when they meet in a line, that is in exactly two vectors. -/
def symplecticTwoTwo : SimpleGraph (Fin 15) where
  Adj i j := #(lagrangian i ∩ lagrangian j) = 2
  symm := ⟨fun i j h => by rwa [inter_comm]⟩
  loopless := ⟨by decide +kernel⟩

/-- Vertices of `C_2(2)` are adjacent exactly when the two subspaces share two vectors. -/
theorem symplecticTwoTwo_adj {i j : Fin 15} :
    symplecticTwoTwo.Adj i j ↔ #(lagrangian i ∩ lagrangian j) = 2 := Iff.rfl

instance : DecidableRel symplecticTwoTwo.Adj := fun i j =>
  inferInstanceAs (Decidable (#(lagrangian i ∩ lagrangian j) = 2))

/-- `C_2(2)` is strongly regular with parameters `(15, 6, 1, 3)`: it has `15` vertices and valency
`6`, adjacent vertices have `1` common neighbour, and distinct nonadjacent vertices have `3`. -/
theorem isSRGWith_symplecticTwoTwo : symplecticTwoTwo.IsSRGWith 15 6 1 3 where
  card := Fintype.card_fin 15
  regular := by
    intro v
    revert v
    decide +kernel
  of_adj := by decide +kernel
  of_not_adj := by
    intro v w _
    revert v w
    decide +kernel

section AdjMatrix

variable (R : Type*) [CommRing R]

/-- `(A - 1) (A + 3) = 3 J` for the adjacency matrix `A` of `C_2(2)` and the all-ones matrix `J`. -/
private lemma adjMatrix_symplecticTwoTwo_quadratic :
    (symplecticTwoTwo.adjMatrix R - 1) * (symplecticTwoTwo.adjMatrix R + (3 : ℕ) • 1) =
      (3 : ℕ) • Matrix.of 1 := by
  classical
  have h := isSRGWith_symplecticTwoTwo.matrix_eq (α := R)
  have hJ := one_add_adjMatrix_add_compl_adjMatrix_eq_of_one (G := symplecticTwoTwo) (α := R)
  rw [compl_adjMatrix_eq_adjMatrix_compl] at hJ
  calc (symplecticTwoTwo.adjMatrix R - 1) * (symplecticTwoTwo.adjMatrix R + (3 : ℕ) • 1)
    _ = symplecticTwoTwo.adjMatrix R ^ 2 + (2 : ℕ) • symplecticTwoTwo.adjMatrix R -
          (3 : ℕ) • 1 := by noncomm_ring
    _ = _ := by rw [h, ← hJ]; noncomm_ring

/-- The adjacency matrix `A` of `C_2(2)` satisfies `(A - 6) (A - 1) (A + 3) = 0`. -/
theorem adjMatrix_symplecticTwoTwo_cubic :
    (symplecticTwoTwo.adjMatrix R - 6) * (symplecticTwoTwo.adjMatrix R - 1) *
      (symplecticTwoTwo.adjMatrix R + 3) = 0 := by
  have hAJ : symplecticTwoTwo.adjMatrix R * Matrix.of 1 = (6 : ℕ) • Matrix.of 1 := by
    ext i j
    have := adjMatrix_mulVec_const_apply_of_regular (α := R) (a := 1)
      isSRGWith_symplecticTwoTwo.regular (v := i)
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  have h3 : (3 : Matrix (Fin 15) (Fin 15) R) = (3 : ℕ) • 1 := by simp
  have h6 : (6 : Matrix (Fin 15) (Fin 15) R) = (6 : ℕ) • 1 := by simp
  rw [h3, h6, mul_assoc, adjMatrix_symplecticTwoTwo_quadratic, mul_smul_comm, sub_mul, hAJ,
    smul_mul_assoc, one_mul, sub_self, smul_zero]

end AdjMatrix

/-- **Eigenvalues of `C_2(2)`**: the minimal polynomial over `ℚ` of the adjacency matrix of
`C_2(2)` is `∏_{j ≤ 2} (X - θ_j) = (X - 6) (X - 1) (X + 3)`, where `θ_j` are the eigenvalues of
the dual polar array with `m = 2`, `q = 2` and `s = 2`. So the adjacency eigenvalues of `C_2(2)`
are exactly `θ_0 = 6`, `θ_1 = 1` and `θ_2 = -3`. -/
theorem minpoly_adjMatrix_symplecticTwoTwo :
    minpoly ℚ (symplecticTwoTwo.adjMatrix ℚ) =
      ∏ j ∈ range 3, (X - C (eigenvalue 2 (2 : ℚ) 2 j)) := by
  have hprod : ∏ j ∈ range 3, (X - C (eigenvalue 2 (2 : ℚ) 2 j)) =
      (X - C 6) * (X - C 1) * (X + C 3) := by
    have h0 : eigenvalue 2 (2 : ℚ) 2 0 = 6 := by norm_num [eigenvalue, sum_range_succ]
    have h1 : eigenvalue 2 (2 : ℚ) 2 1 = 1 := by norm_num [eigenvalue, sum_range_succ]
    have h2 : eigenvalue 2 (2 : ℚ) 2 2 = -3 := by norm_num [eigenvalue, sum_range_succ]
    rw [prod_range_succ, prod_range_succ, prod_range_one, h0, h1, h2, C_neg, sub_neg_eq_add]
  have hdeg : ((X - C 6) * (X - C 1) * (X + C 3) : ℚ[X]).degree = 3 := by
    rw [degree_mul, degree_mul, degree_X_sub_C, degree_X_sub_C, degree_X_add_C]
    rfl
  have hsq : ∀ i j, (symplecticTwoTwo.adjMatrix ℚ * symplecticTwoTwo.adjMatrix ℚ) i j =
      3 * (1 : Matrix (Fin 15) (Fin 15) ℚ) i j - 2 * symplecticTwoTwo.adjMatrix ℚ i j + 3 := by
    intro i j
    have h : symplecticTwoTwo.adjMatrix ℚ * symplecticTwoTwo.adjMatrix ℚ =
        (3 : ℕ) • 1 - (2 : ℕ) • symplecticTwoTwo.adjMatrix ℚ + (3 : ℕ) • Matrix.of 1 := by
      rw [← adjMatrix_symplecticTwoTwo_quadratic]
      noncomm_ring
    rw [h]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      Pi.one_apply]
    norm_num
  have h01 : symplecticTwoTwo.Adj 0 1 := by decide +kernel
  have h04 : ¬symplecticTwoTwo.Adj 0 4 := by decide +kernel
  rw [hprod]
  refine (minpoly.unique' ℚ _ ((monic_X_sub_C 6).mul (monic_X_sub_C 1) |>.mul (monic_X_add_C 3))
    ?_ fun q hq => ?_).symm
  · simpa [map_ofNat] using adjMatrix_symplecticTwoTwo_cubic ℚ
  · by_contra! hcon
    obtain ⟨hq0, hqA⟩ := hcon
    have hsum := q.as_sum_range' 3 ((natDegree_lt_iff_degree_lt hq0).mpr (hq.trans_eq hdeg))
    have hA : aeval (symplecticTwoTwo.adjMatrix ℚ) q = q.coeff 0 • 1 +
        q.coeff 1 • symplecticTwoTwo.adjMatrix ℚ +
        q.coeff 2 • (symplecticTwoTwo.adjMatrix ℚ * symplecticTwoTwo.adjMatrix ℚ) := by
      conv_lhs => rw [hsum]
      simp [sum_range_succ, aeval_monomial, pow_two, Algebra.algebraMap_eq_smul_one]
    have e : ∀ j, q.coeff 0 * (1 : Matrix (Fin 15) (Fin 15) ℚ) 0 j +
        q.coeff 1 * symplecticTwoTwo.adjMatrix ℚ 0 j +
        q.coeff 2 * (3 * (1 : Matrix (Fin 15) (Fin 15) ℚ) 0 j -
          2 * symplecticTwoTwo.adjMatrix ℚ 0 j + 3) = 0 := fun j => by
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hsq, Matrix.zero_apply]
        using Matrix.ext_iff.mpr (hA.symm.trans hqA) 0 j
    have c2 : q.coeff 2 = 0 := by simpa [Matrix.one_apply, adjMatrix_apply, h04] using e 4
    have c1 : q.coeff 1 = 0 := by simpa [Matrix.one_apply, adjMatrix_apply, h01, c2] using e 1
    have c0 : q.coeff 0 = 0 := by simpa [Matrix.one_apply, adjMatrix_apply, c2] using e 0
    exact hq0 (by rw [hsum]; simp [sum_range_succ, c0, c1, c2])

end Cslib.DualPolar
