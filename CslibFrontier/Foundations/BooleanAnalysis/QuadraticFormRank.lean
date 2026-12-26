/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticForm
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.LinearAlgebra.Matrix.RealRankLindsey
import Mathlib.Tactic.Ring

/-!
# Real-rank Lindsey bound across a coordinate cut

The polar cross term controls the signed sum of a quadratic form against any matrix on the two
halves of the Boolean cube. The two diagonal terms contribute row and column signs. The bound
charges the real rank and squared Frobenius norm of the weight matrix.

## Main results

* `Cslib.BitString.sq_sum_signVal_quadForm_mul_le_rank` transfers the weighted bilinear
  inequality to Boolean coordinates.

## References

* [S. Jukna, *Extremal Combinatorics*, Ch. 14][Jukna2011]
-/

public section

namespace Cslib.BitString

open Set Matrix Cslib.ForMathlib.Matrix

open Classical in
/-- Across a coordinate cut, the squared signed sum of a real matrix against a quadratic form
is at most its rank times its squared Frobenius norm times two to the polar cut deficiency. -/
theorem sq_sum_signVal_quadForm_mul_le_rank {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι) (M : Matrix (X → Bool) (↥Xᶜ → Bool) ℝ) :
    let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
    (∑ a, ∑ b, signVal (quadForm Q (e.symm (a, b))) * M a b) ^ 2 *
        2 ^ (Q + Qᵀ).cutRank X ≤
      (M.rank : ℝ) * 2 ^ Fintype.card ι * ∑ a, ∑ b, M a b ^ 2 := by
  intro e
  let eX := (toZModSpace X).toEquiv
  let eY := (toZModSpace ↥Xᶜ).toEquiv
  let C := (Q + Qᵀ).submatrix ((↑) : X → ι) ((↑) : ↥Xᶜ → ι)
  let g (u : X → ZMod 2) : ℝ := (-1) ^ (u ⬝ᵥ Q.submatrix (↑) (↑) *ᵥ u).val
  let h (w : ↥Xᶜ → ZMod 2) : ℝ := (-1) ^ (w ⬝ᵥ Q.submatrix (↑) (↑) *ᵥ w).val
  let Mz := M.submatrix eX.symm eY.symm
  have hsum : (∑ a, ∑ b, signVal (quadForm Q (e.symm (a, b))) * M a b) =
      ∑ u, ∑ w, Mz u w * g u * h w * (-1 : ℝ) ^ (u ⬝ᵥ C *ᵥ w).val := by
    refine Fintype.sum_equiv eX _ _ fun a => Fintype.sum_equiv eY _ _ fun b => ?_
    let v := fun i => bitEquiv.symm (e.symm (a, b) i)
    have ha : X.domRestrict v = eX a :=
      congrArg (fun p => eX p.1) (e.apply_symm_apply (a, b))
    have hb : Xᶜ.domRestrict v = eY b :=
      congrArg (fun p => eY p.2) (e.apply_symm_apply (a, b))
    rw [signVal, ← neg_one_pow_val_eq]
    simp only [← bitEquiv_symm_apply]
    rw [dotProduct_mulVec_self_eq_add Q X, ha, hb,
      ZMod.neg_one_pow_val_add, ZMod.neg_one_pow_val_add]
    simp only [Mz, submatrix_apply, Equiv.symm_apply_apply, g, h, C]
    ring
  have hfrob : (∑ a, ∑ b, M a b ^ 2) = ∑ u, ∑ w, Mz u w ^ 2 :=
    Fintype.sum_equiv eX _ _ fun a => Fintype.sum_equiv eY _ _ fun b => by simp [Mz]
  rw [hsum, hfrob, (Q + Qᵀ).cutRank_eq_rank X]
  refine (sq_sum_matrix_bilinear_mul_two_pow_rank_le C Mz g h
    (fun _ => by simp [g]) (fun _ => by simp [h])).trans_eq ?_
  rw [show Mz.rank = M.rank from Matrix.rank_submatrix _ _ _, mul_assoc _ ((2 : ℝ) ^ _),
    ← pow_add, show Fintype.card X + Fintype.card ↥Xᶜ = Fintype.card ι from by
      exact Fintype.card_sum.symm.trans (Fintype.card_congr (Equiv.sumCompl (· ∈ X))),
    mul_right_comm]

end Cslib.BitString
