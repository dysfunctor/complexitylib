/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Griesmer
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MacWilliams
public import CslibFrontier.Foundations.Data.Code.ParityCheck
import CslibFrontier.Foundations.Data.Hamming

/-!
# Weight enumerators of simplex and Hamming codes

The simplex encoder has one zero message and every other message maps to a word of
the same weight. Its weight enumerator therefore has two terms. MacWilliams' identity
gives the weight enumerator of the dual Hamming code, as in [Roth2006],
Examples 4.4 and 4.5.
-/

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset Matrix MvPolynomial
open Cslib.BitString (orthogonal orthogonal_range_transpose_mulVecLin)

variable {F : Type*} [Field F] {n k : ℕ}

private theorem reindexedSimplexCode_eq_range (e : Fin n ≃ SimplexPoint F k) :
    (simplexCode F k).map (LinearEquiv.funCongrLeft F F e).toLinearMap =
      LinearMap.range ((LinearEquiv.funCongrLeft F F e).toLinearMap.comp (simplexEncode F k)) := by
  ext c
  rw [LinearMap.range_comp, Submodule.mem_map, Submodule.mem_map]
  simp only [mem_simplexCode, LinearMap.mem_range]

/-- The dual of a simplex code is the Hamming code whose checks have one normalized
projective point as each column, in the coordinate order specified by `e`. -/
theorem orthogonal_simplexCode (e : Fin n ≃ SimplexPoint F k) :
    orthogonal ((simplexCode F k).map (LinearEquiv.funCongrLeft F F e).toLinearMap) =
      parityCheckCode (projectiveCheckMatrix e) := by
  let H := projectiveCheckMatrix e
  have hH : H.transpose.mulVecLin =
      (LinearEquiv.funCongrLeft F F e).toLinearMap.comp (simplexEncode F k) := by
    apply LinearMap.ext
    intro x
    funext j
    change (e j).val ⬝ᵥ x = simplexEncode F k x (e j)
    rw [simplexEncode_apply, dotProduct_comm]
  rw [reindexedSimplexCode_eq_range, ← hH, orthogonal_range_transpose_mulVecLin]
  rfl

variable [Fintype F] [DecidableEq F]

open Classical in
/-- The homogeneous weight enumerator of the simplex code has only the zero and the
constant nonzero weight terms. The equivalence supplies an arbitrary order on the
projective coordinates for the existing homogeneous enumerator. -/
theorem homWeightEnum_simplexCode (e : Fin n ≃ SimplexPoint F k) :
    homWeightEnum ((simplexCode F k).map (LinearEquiv.funCongrLeft F F e).toLinearMap) =
      X 0 ^ n + C (((Fintype.card F ^ k : ℕ) : ℤ) - 1) *
        X 0 ^ (n - Fintype.card F ^ (k - 1)) * X 1 ^ (Fintype.card F ^ (k - 1)) := by
  let E := LinearEquiv.funCongrLeft F F e
  let enc := E.toLinearMap.comp (simplexEncode F k)
  have hinj : Function.Injective enc := E.injective.comp (simplexEncode_injective F k)
  rw [reindexedSimplexCode_eq_range, homWeightEnum_eq_sum_monomials]
  let : Fintype (LinearMap.range enc) := Subtype.fintype (· ∈ LinearMap.range enc)
  change (∑ c : LinearMap.range enc, (X 0 : MvPolynomial (Fin 2) ℤ) ^ (n - vecHammingWeight c.val) *
    X 1 ^ vecHammingWeight c.val) = _
  let iso := LinearEquiv.ofInjective enc hinj
  have hreindex :
      (∑ x : Fin k → F, (X 0 : MvPolynomial (Fin 2) ℤ) ^ (n - vecHammingWeight (enc x)) *
        X 1 ^ vecHammingWeight (enc x)) =
      ∑ c : LinearMap.range enc,
        X 0 ^ (n - vecHammingWeight c.val) * X 1 ^ vecHammingWeight c.val :=
    Fintype.sum_equiv iso.toEquiv _ _ (fun _ => rfl)
  refine hreindex.symm.trans ?_
  have hwt (x : Fin k → F) (hx : x ≠ 0) :
      vecHammingWeight (enc x) = Fintype.card F ^ (k - 1) := by
    change hammingNorm (simplexEncode F k x ∘ e) = _
    rw [Cslib.ForMathlib.hammingNorm_comp_equiv, hammingNorm_simplexEncode hx]
  rw [← sum_erase_add _ _ (mem_univ (0 : Fin k → F)), enc.map_zero,
    (vecHammingWeight_eq_zero_iff _).2 rfl, Nat.sub_zero, pow_zero, mul_one]
  rw [sum_congr rfl (fun x hx => by rw [hwt x (ne_of_mem_erase hx)]), sum_const,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  have hcard : 1 ≤ Fintype.card F ^ k := Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero _ Fintype.card_ne_zero)
  have hcoeff : (((Fintype.card F ^ k - 1 : ℕ) : ℤ)) =
      ((Fintype.card F ^ k : ℕ) : ℤ) - 1 := by rw [Nat.cast_sub hcard, Nat.cast_one]
  rw [← hcoeff, map_natCast]
  ring

open Classical in
/-- MacWilliams' identity applied to the simplex code, in the integral form that
multiplies the Hamming code's homogeneous weight enumerator by the simplex cardinality. -/
theorem homWeightEnum_hammingCode (e : Fin n ≃ SimplexPoint F k) :
    C (((Fintype.card F ^ k : ℕ) : ℤ)) *
        homWeightEnum (parityCheckCode (projectiveCheckMatrix e)) =
      (X 0 + C ((Fintype.card F : ℤ) - 1) * X 1) ^ n +
        C (((Fintype.card F ^ k : ℕ) : ℤ) - 1) *
          (X 0 + C ((Fintype.card F : ℤ) - 1) * X 1) ^
            (n - Fintype.card F ^ (k - 1)) * (X 0 - X 1) ^ (Fintype.card F ^ (k - 1)) := by
  have hdim : Module.finrank F ((simplexCode F k).map
      (LinearEquiv.funCongrLeft F F e).toLinearMap) = k := by
    rw [LinearEquiv.finrank_map_eq,
      finrank_simplexCode]
  have hm := macwilliams_homWeightEnum
    ((simplexCode F k).map (LinearEquiv.funCongrLeft F F e).toLinearMap)
  rw [hdim, homWeightEnum_simplexCode] at hm
  rw [← homWeightEnum_congr (orthogonal_simplexCode e)]
  simpa using hm

end Cslib.Code.MacWilliamsGleason
