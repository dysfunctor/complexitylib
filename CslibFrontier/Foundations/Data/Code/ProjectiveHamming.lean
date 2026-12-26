/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Normalized projective coordinates for Hamming and simplex codes

Every nonzero vector is a unique nonzero scalar multiple of a normalized projective
point. The normalized points give the columns of a projective Hamming check matrix.
-/

@[expose] public section

namespace Cslib.Code

open Finset

/-- Normalized projective points in `Fin k → F`: vectors whose first nonzero entry is `1`. -/
abbrev SimplexPoint (F : Type*) [Zero F] [One F] (k : ℕ) : Type _ :=
  {v : Fin k → F // ∃ i : Fin k, v i = 1 ∧ ∀ j < i, v j = 0}

/-- Scaling normalized projective points by units bijects onto nonzero vectors. -/
noncomputable def simplexPointProdUnitsEquivNeZero (F : Type*) [Field F] [DecidableEq F]
    (k : ℕ) : SimplexPoint F k × Fˣ ≃ {w : Fin k → F // w ≠ 0} where
  toFun pu := ⟨(pu.2 : F) • pu.1.val, by
    obtain ⟨i, hi1, -⟩ := pu.1.property
    exact fun h0 => pu.2.ne_zero <| by
      simpa only [Pi.smul_apply, smul_eq_mul, hi1, mul_one, Pi.zero_apply] using congrFun h0 i⟩
  invFun w :=
    let S : Finset (Fin k) := univ.filter fun i => w.val i ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 w.property; exact ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
    let i₀ : Fin k := S.min' hS
    have hi₀ : w.val i₀ ≠ 0 := (mem_filter.1 (S.min'_mem hS)).2
    ⟨⟨(w.val i₀)⁻¹ • w.val, i₀, by simp [hi₀], fun j hj => by
        have hj_not : j ∉ S := fun hjS => not_le_of_gt hj (S.min'_le j hjS)
        have hj0 : w.val j = 0 := not_not.1 fun hne => hj_not (mem_filter.2 ⟨mem_univ j, hne⟩)
        simp [hj0]⟩,
      Units.mk0 (w.val i₀) hi₀⟩
  left_inv := by
    rintro ⟨⟨v, i, hi1, hzero⟩, u⟩
    dsimp only
    set w : Fin k → F := (u : F) • v
    let S : Finset (Fin k) := univ.filter fun idx => w idx ≠ 0
    have hiS : i ∈ S := mem_filter.2 ⟨mem_univ _, by simp [w, hi1, u.ne_zero]⟩
    have hmin_eq : S.min' ⟨i, hiS⟩ = i :=
      le_antisymm (S.min'_le i hiS) (not_lt.1 fun hlt' => by
        have hmem := (mem_filter.1 (S.min'_mem ⟨i, hiS⟩)).2
        simp [w, hzero _ hlt'] at hmem)
    have hwi : w (S.min' ⟨i, hiS⟩) = (u : F) := by rw [hmin_eq]; simp [w, hi1]
    refine Prod.ext (Subtype.ext ?_) (Units.ext hwi)
    change (w (S.min' _))⁻¹ • w = v
    rw [hwi, smul_smul, inv_mul_cancel₀ u.ne_zero, one_smul]
  right_inv := by
    rintro ⟨w, hw⟩
    ext idx
    dsimp only [Units.val_mk0]
    simp only [Pi.smul_apply, smul_eq_mul]
    set S : Finset (Fin k) := univ.filter fun i => w i ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw; exact ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
    rw [← mul_assoc, mul_inv_cancel₀ (mem_filter.1 (S.min'_mem hS)).2, one_mul]

/-- The number of normalized projective points times the number of units equals the
number of nonzero vectors. -/
theorem card_simplexPoint_mul (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    Fintype.card (SimplexPoint F k) * (Fintype.card F - 1) = Fintype.card F ^ k - 1 := by
  have hbij := Fintype.card_congr (simplexPointProdUnitsEquivNeZero F k)
  rwa [Fintype.card_prod, Fintype.card_units, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Fintype.card_fun, Fintype.card_fin] at hbij

/-- The projective Hamming parity-check matrix with an ordering of its normalized columns. -/
def projectiveCheckMatrix {F : Type*} [Zero F] [One F] {n k : ℕ}
    (e : Fin n ≃ SimplexPoint F k) : Matrix (Fin k) (Fin n) F :=
  Matrix.of fun i j => (e j).val i

end Cslib.Code
