/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount

/-!
# Dot-product orthogonal complements

The orthogonal complement of a coordinate submodule consists of vectors whose dot products
with its elements vanish. For a matrix, the complement of its row space is its kernel.
Over a field the two dimensions add to the ambient dimension and taking the complement twice
recovers the original submodule.
-/

assert_not_exists Real

public section

namespace Cslib.BitString

open Matrix Module

/-- The standard dot-product orthogonal complement (dual code) `{y | ∀ x ∈ V, x ⬝ᵥ y = 0}` of a
submodule `V` of `ι → R`. -/
def orthogonal {R ι : Type*} [CommRing R] [Fintype ι] (V : Submodule R (ι → R)) :
    Submodule R (ι → R) where
  carrier := {y | ∀ x ∈ V, x ⬝ᵥ y = 0}
  zero_mem' x _ := dotProduct_zero x
  add_mem' {y₁ y₂} hy₁ hy₂ x hx := by rw [dotProduct_add, hy₁ x hx, hy₂ x hx, add_zero]
  smul_mem' c y hy x hx := by rw [dotProduct_smul, hy x hx, smul_zero]

@[simp]
theorem mem_orthogonal {R ι : Type*} [CommRing R] [Fintype ι] {V : Submodule R (ι → R)}
    {y : ι → R} :
    y ∈ orthogonal V ↔ ∀ x ∈ V, x ⬝ᵥ y = 0 :=
  Iff.rfl

theorem le_orthogonal_orthogonal {R ι : Type*} [CommRing R] [Fintype ι]
    (V : Submodule R (ι → R)) :
    V ≤ orthogonal (orthogonal V) := fun x hx y hy => dotProduct_comm x y ▸ hy x hx

/-- Over any commutative ring, the orthogonal complement of the row space `range Hᵀ.mulVecLin` is
the kernel `ker H.mulVecLin`. -/
theorem orthogonal_range_transpose_mulVecLin {R κ ι : Type*} [CommRing R] [Fintype κ] [Fintype ι]
    (H : Matrix κ ι R) :
    orthogonal (LinearMap.range H.transpose.mulVecLin) = LinearMap.ker H.mulVecLin := by
  ext y
  classical
  simp only [mem_orthogonal, LinearMap.mem_range, mulVecLin_apply, forall_exists_index,
    forall_apply_eq_imp_iff, mulVec_transpose, ← dotProduct_mulVec, LinearMap.mem_ker]
  exact ⟨fun h => funext fun i => by simpa using h (Pi.single i 1), fun h _ => by simp [h]⟩

/-- Over a field `K`, `dim K (orthogonal W) + dim K W = |ι|`. -/
theorem finrank_orthogonal_add_finrank {K ι : Type*} [Field K] [Fintype ι]
    (W : Submodule K (ι → K)) :
    finrank K (orthogonal W) + finrank K W = Fintype.card ι := by
  let b := Module.finBasis K W
  let M : Matrix (Fin (finrank K W)) ι K := Matrix.of fun i j => (b i).val j
  have hrange : LinearMap.range M.transpose.mulVecLin = W := by
    rw [show M.transpose.mulVecLin = W.subtype.comp (Fintype.linearCombination K b) from
      LinearMap.ext fun _ => funext fun _ => by
        simp [M, mulVec, dotProduct, Fintype.linearCombination_apply, mul_comm]]
    simp [LinearMap.range_comp, Fintype.range_linearCombination, b.span_eq]
  have h := Matrix.rank_add_finrank_ker_mulVecLin M
  rwa [← rank_transpose, ← finrank_range_mulVecLin, hrange,
    ← orthogonal_range_transpose_mulVecLin, hrange, add_comm] at h

/-- Over a field `K`, the double orthogonal complement of a subspace `W` of `ι → K` is `W`. -/
@[simp]
theorem orthogonal_orthogonal {K ι : Type*} [Field K] [Fintype ι] (W : Submodule K (ι → K)) :
    orthogonal (orthogonal W) = W :=
  (Submodule.eq_of_le_of_finrank_eq (le_orthogonal_orthogonal W) <| by
    grind [finrank_orthogonal_add_finrank W, finrank_orthogonal_add_finrank (orthogonal W)]).symm

/-- Over a field `K`, the orthogonal complement of `ker H.mulVecLin` is the row space
`range Hᵀ.mulVecLin`. -/
theorem orthogonal_ker_mulVecLin {K κ ι : Type*} [Field K] [Fintype κ] [Fintype ι]
    (H : Matrix κ ι K) :
    orthogonal (LinearMap.ker H.mulVecLin) = LinearMap.range H.transpose.mulVecLin := by
  rw [← orthogonal_range_transpose_mulVecLin, orthogonal_orthogonal]

end Cslib.BitString
