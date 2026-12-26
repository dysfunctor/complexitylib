/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.AlternantCode
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Binary narrow-sense alternant codes

For binary words, squaring the parity check of exponent `j` gives the check of exponent `2 * j`.
Thus a narrow-sense alternant code can be checked using only the positive odd exponents below the
designed distance. This improves the dimension bound and explains why increasing the designed
distance from two to three cuts down the GRS code without losing any of its binary words.

## Main results

* `mem_alternantCode_binary_narrow_iff`: membership using the odd-exponent checks.
* `sub_le_finrank_alternantCode_binary_narrow`: the improved dimension bound.
* `alternantCode_binary_distance_two_eq_three`: the binary subfield subcode stays the same
  when adding the square check, though the GRS code over the extension field shrinks.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Example 5.5 and Problem 5.24][Roth2006]
-/

public section

namespace Cslib.Code

variable {E ι : Type*} [Field E] [Algebra (ZMod 2) E] [Fintype ι]

/-- Squaring a narrow-sense parity check doubles its exponent on binary words. -/
private theorem binaryCheck_double (α : ι → E) (c : ι → ZMod 2) (j : ℕ) :
    (∑ i, algebraMap (ZMod 2) E (c i) * α i ^ j) ^ 2 =
      ∑ i, algebraMap (ZMod 2) E (c i) * α i ^ (2 * j) := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  change frobenius E 2 (∑ i, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [frobenius_def, mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul, Nat.mul_comm j 2]

/-- A binary narrow-sense alternant word satisfies the full parity check exactly when it
satisfies the checks at the positive odd exponents below `D` [Roth2006], Example 5.5. -/
theorem mem_alternantCode_binary_narrow_iff {α : ι → E} {c : ι → ZMod 2} {D : ℕ} :
    c ∈ alternantCode (ZMod 2) α α D ↔
      ∀ j : Fin (D / 2), ∑ i, algebraMap (ZMod 2) E (c i) * α i ^ (2 * j.val + 1) = 0 := by
  have hChecks : c ∈ alternantCode (ZMod 2) α α D ↔
      ∀ j < D - 1, ∑ i, algebraMap (ZMod 2) E (c i) * α i ^ (j + 1) = 0 := by
    rw [alternantCode, mem_subfieldSubcode, mem_parityCheckCode_grsParityCheck]
    simp only [Pi.mul_apply, pow_succ', mul_assoc]
  rw [hChecks]
  constructor
  · intro h j
    have hj := j.isLt
    exact h (2 * j.val) (by omega)
  intro h j hj
  have allChecks (e : ℕ) (he : 0 < e) (heD : e < D) :
      ∑ i, algebraMap (ZMod 2) E (c i) * α i ^ e = 0 := by
    induction e using Nat.strong_induction_on with
    | ind e ih =>
      by_cases hodd : e % 2 = 1
      · simpa only [show 2 * (e / 2) + 1 = e by omega] using
          h ⟨e / 2, by omega⟩
      · rw [show e = 2 * (e / 2) by omega, ← binaryCheck_double,
          ih (e / 2) (by omega) (by omega) (by omega), zero_pow (by decide : (2 : ℕ) ≠ 0)]
  exact allChecks (j + 1) (by omega) (by omega)

/-- **Binary narrow-sense alternant dimension bound** [Roth2006], Example 5.5.
There are `D / 2` odd-exponent checks over `E`. For odd `D` this is Roth's
`(D - 1) / 2`. Neither distinctness nor nonvanishing of the locators is needed. -/
theorem sub_le_finrank_alternantCode_binary_narrow [FiniteDimensional (ZMod 2) E]
    (α : ι → E) (D : ℕ) :
    Fintype.card ι - (D / 2) * Module.finrank (ZMod 2) E ≤
      Module.finrank (ZMod 2) (alternantCode (ZMod 2) α α D) := by
  let H : Matrix (Fin (D / 2)) ι E := Matrix.of fun j i => α i ^ (2 * j.val + 1)
  have hCode : subfieldSubcode (ZMod 2) (parityCheckCode H) = alternantCode (ZMod 2) α α D := by
    ext c
    rw [mem_subfieldSubcode, mem_parityCheckCode_iff_forall_dotProduct,
      mem_alternantCode_binary_narrow_iff]
    simp only [H, dotProduct, Matrix.of_apply, mul_comm]
  have hRank := card_le_finrank_parityCheckCode_add
    (ForMathlib.Matrix.basisExpand (Module.finBasis (ZMod 2) E) H)
  rw [parityCheckCode_basisExpand, hCode, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.mul_comm (Module.finrank (ZMod 2) E)] at hRank
  omega

/-- **Roth Problem 5.24.** A second narrow-sense parity check leaves the binary subfield
subcode unchanged and gives a strict subcode over the extension field. The two GRS codes have
parameters `[N, N - 1, 2]` and `[N, N - 2, 3]` by
`finrank_minDist_parityCheckCode_grsParityCheck`. -/
theorem alternantCode_binary_distance_two_eq_three {N : ℕ} {α : Fin N → E}
    (hN : 3 ≤ N) (hα : Function.Injective α) (hα0 : ∀ i, α i ≠ 0) :
    alternantCode (ZMod 2) α α 2 = alternantCode (ZMod 2) α α 3 ∧
      parityCheckCode (grsParityCheck α α 2) < parityCheckCode (grsParityCheck α α 1) := by
  refine ⟨?_, lt_of_le_of_ne ?_ ?_⟩
  · ext c
    rw [mem_alternantCode_binary_narrow_iff, mem_alternantCode_binary_narrow_iff]
  · intro c hc
    exact mem_parityCheckCode_grsParityCheck.mpr fun j hj =>
      mem_parityCheckCode_grsParityCheck.mp hc j (by omega)
  · classical
    have h1 := (finrank_minDist_parityCheckCode_grsParityCheck
      (k := N - 1) (by omega) (by omega) hα hα0).1
    have h2 := (finrank_minDist_parityCheckCode_grsParityCheck
      (k := N - 2) (by omega) (by omega) hα hα0).1
    rw [show N - (N - 1) = 1 by omega] at h1
    rw [show N - (N - 2) = 2 by omega] at h2
    intro hEq
    rw [hEq, h1] at h2
    omega

-- At designed distances zero and one there are no checks, even at a zero locator.
private example (c : Fin 1 → ZMod 2) :
    c ∈ alternantCode (ZMod 2) (0 : Fin 1 → ZMod 2) 0 0 ∧
      c ∈ alternantCode (ZMod 2) (0 : Fin 1 → ZMod 2) 0 1 := by
  constructor <;> exact mem_alternantCode_binary_narrow_iff.mpr fun j => Fin.elim0 j

-- The three nonzero elements of GF(4) witness the source hypotheses and give positive dimension.
private example :
    ∃ α : Fin 3 → GaloisField 2 2, Function.Injective α ∧ (∀ i, α i ≠ 0) ∧
      1 ≤ Module.finrank (ZMod 2) (alternantCode (ZMod 2) α α 3) := by
  classical
  let E := GaloisField 2 2
  let : Fintype Eˣ := Fintype.ofFinite Eˣ
  have hCard : Fintype.card Eˣ = 3 := by
    rw [Fintype.card_eq_nat_card, Nat.card_units, GaloisField.card 2 2 (by decide)]
    decide
  let loc := (Fintype.equivFinOfCardEq hCard).symm
  refine ⟨fun i => (loc i : E), Units.val_injective.comp loc.injective,
    fun i => (loc i).ne_zero, ?_⟩
  have hDegree : Module.finrank (ZMod 2) E = 2 := GaloisField.finrank 2 (by decide)
  have hRank := sub_le_finrank_alternantCode_binary_narrow (fun i => (loc i : E)) 3
  rw [Fintype.card_fin, hDegree] at hRank
  exact hRank

end Cslib.Code
