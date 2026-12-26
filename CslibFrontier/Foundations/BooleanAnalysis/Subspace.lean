/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Support.Equiv
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
import Mathlib.Algebra.BigOperators.Field

/-!
# Fourier analysis on binary subspaces

A binary subspace is a `Submodule Bool (ι → Bool)`. The dual vector indexing a Fourier
coefficient on `S` is `supportEquiv.symm S`. Averaging a character over a subspace tests
membership of its index in the orthogonal complement. Applied to a Fourier expansion this
gives Poisson summation. Applied to the orthogonal complement itself it gives the expansion
of the uniform density on a coset.

## Main results

* `Cslib.BitString.fourierCoeff_mulVec_add` sums over fibers of the transpose, giving the
  inverse transpose rule for invertible matrices and a sparsity bound for all affine maps.
* `Cslib.BitString.expect_add_submodule` gives the average on a coset by Poisson summation.
* `Cslib.BitString.sum_chi_mul_chi_orthogonal` expands the density of a coset.
* `Cslib.BitString.fourierCoeff_ite_add_mem` computes its indicator's Fourier coefficients.
* `Cslib.BitString.card_filter_fourierCoeff_ite_add_mem_ne_zero` and
  `Cslib.BitString.sum_abs_fourierCoeff_ite_add_mem` give the sparsity and spectral one-norm.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §§3.2–3.3.
-/

public section

namespace Cslib.BitString

open Finset Module
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Affine

open Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Affine changes of variables** [O'Donnell, Exercise 3.1][ODonnell2014].
Even for a singular or rectangular matrix the new coefficient is the sum over the fiber
of the transpose. We write `Mᵀ *ᵥ w` as `w ᵥ* M`. -/
theorem fourierCoeff_mulVec_add (f : (κ → Bool) → ℝ) (M : Matrix κ ι Bool) (a : κ → Bool)
    (S : Finset ι) :
    fourierCoeff (fun x => f (M *ᵥ x + a)) S =
      ∑ T with supportEquiv (supportEquiv.symm T ᵥ* M) = S, chi ℝ T a * fourierCoeff f T := by
  have he (x : ι → Bool) : f (M *ᵥ x + a) =
      ∑ T, (chi ℝ T a * fourierCoeff f T) * chi ℝ (supportEquiv (supportEquiv.symm T ᵥ* M)) x := by
    rw [← sum_fourierCoeff_mul_chi f (M *ᵥ x + a)]
    refine sum_congr rfl fun T _ => ?_
    obtain ⟨w, rfl⟩ := supportEquiv.surjective T
    rw [Equiv.symm_apply_apply, chi_add, supportEquiv_apply, supportEquiv_apply,
      ← signVal_dotProduct, ← signVal_dotProduct (w ᵥ* M), dotProduct_mulVec]
    ac_rfl
  simp only [fourierCoeff, he, sum_mul, mul_assoc, expect_sum_comm, sum_filter, ← mul_expect,
    expect_chi_mul_chi, mul_ite, mul_one, mul_zero]

/-- For invertible `M` the fiber is a singleton, giving the inverse transpose rule and the
translation phase. Set `a = 0` for the linear case [O'Donnell, Exercise 3.1][ODonnell2014]. -/
theorem fourierCoeff_units_mulVec_add (f : (ι → Bool) → ℝ) (M : (Matrix ι ι Bool)ˣ)
    (a : ι → Bool) (w : ι → Bool) :
    fourierCoeff (fun x => f (M.val *ᵥ x + a)) (supportEquiv w) =
      chi ℝ (supportEquiv (w ᵥ* M.inv)) a * fourierCoeff f (supportEquiv (w ᵥ* M.inv)) := by
  rw [fourierCoeff_mulVec_add]
  have he (T : Finset ι) : supportEquiv (supportEquiv.symm T ᵥ* M.val) = supportEquiv w ↔
      T = supportEquiv (w ᵥ* M.inv) := by
    rw [Equiv.apply_eq_iff_eq, ← Equiv.symm_apply_eq]
    constructor
    · intro h
      rw [← h, vecMul_vecMul, M.val_inv, vecMul_one]
    · intro h
      rw [h, vecMul_vecMul, M.inv_val, vecMul_one]
  simp only [sum_filter, he, sum_ite_eq', mem_univ, ite_true]

-- The two-bit shear is its own inverse but not its own transpose. Translating its first
-- coordinate switches the sign of the resulting full parity.
private example (S : Finset (Fin 2)) :
    let M : Matrix (Fin 2) (Fin 2) Bool := Matrix.of fun i j => decide (i ≤ j)
    fourierCoeff (fun x => chi ℝ {0} (M *ᵥ x + (fun i => decide (i = 0)))) S =
      if S = {0, 1} then -1 else 0 := by
  intro M
  have hM : M * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  let U : (Matrix (Fin 2) (Fin 2) Bool)ˣ := ⟨M, M, hM, hM⟩
  obtain ⟨w, rfl⟩ := supportEquiv.surjective S
  have he : supportEquiv (w ᵥ* M) = ({0} : Finset (Fin 2)) ↔
      supportEquiv w = {0, 1} := by
    have h : ∀ v : Fin 2 → Bool, supportEquiv (v ᵥ* M) = ({0} : Finset (Fin 2)) ↔
        supportEquiv v = {0, 1} := by decide
    exact h w
  rw [fourierCoeff_units_mulVec_add _ U, fourierCoeff_chi]
  change chi ℝ (supportEquiv (w ᵥ* M)) _ * (if {0} = supportEquiv (w ᵥ* M) then _ else _) = _
  by_cases h : supportEquiv (w ᵥ* M) = ({0} : Finset (Fin 2))
  · rw [ite_eq_left (he.mp h), h, ite_eq_left rfl, mul_one]
    simp [chi]
  · rw [ite_eq_right (mt he.mpr h), ite_eq_right (Ne.symm h), mul_zero]

/-- Pulling back by an affine map cannot increase Fourier sparsity. For the diagonal matrix
of a set `J` and translation zero on `J` this is restriction to a subcube
[O'Donnell, Exercise 3.7(b)][ODonnell2014]. -/
theorem card_filter_fourierCoeff_mulVec_add_ne_zero_le (f : (κ → Bool) → ℝ)
    (M : Matrix κ ι Bool) (a : κ → Bool) :
    #{S | fourierCoeff (fun x => f (M *ᵥ x + a)) S ≠ 0} ≤ #{T | fourierCoeff f T ≠ 0} := by
  refine le_trans (card_le_card ?_) (card_image_le (f := fun T => supportEquiv
    (supportEquiv.symm T ᵥ* M)))
  intro S hS
  rw [mem_filter, fourierCoeff_mulVec_add] at hS
  obtain ⟨T, hT, hne⟩ := exists_ne_zero_of_sum_ne_zero hS.2
  exact mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_univ _, right_ne_zero_of_mul hne⟩,
    (mem_filter.mp hT).2⟩

/-- **Restriction cannot increase Fourier sparsity** [O'Donnell, Exercise 3.7(b)][ODonnell2014].
The mask of the free coordinates is the diagonal of the linear part. -/
theorem card_filter_fourierCoeff_piecewise_ne_zero_le (f : (ι → Bool) → ℝ)
    (J : Finset ι) (z : ι → Bool) :
    #{S | fourierCoeff (fun x => f (J.piecewise x z)) S ≠ 0} ≤ #{T | fourierCoeff f T ≠ 0} := by
  let M := diagonal (J.piecewise (1 : ι → Bool) 0)
  have h : (fun x => f (J.piecewise x z)) =
      fun x => f (M *ᵥ x + J.piecewise (0 : ι → Bool) z) := by
    funext x
    apply congrArg f
    funext i
    by_cases hi : i ∈ J <;> simp [M, mulVec_diagonal, hi]
  rw [h]
  exact card_filter_fourierCoeff_mulVec_add_ne_zero_le f M _

end Affine

variable (H : Submodule Bool (ι → Bool))

section Orthogonal

variable [DecidablePred (· ∈ orthogonal H)]

/-- Only the characters indexed by vectors in the orthogonal complement survive averaging. -/
theorem expect_chi_submodule [Fintype H] (w : ι → Bool) :
    𝔼 x : H, chi ℝ (supportEquiv w) x.val = if w ∈ orthogonal H then 1 else 0 := by
  classical
  let ψ := (chiChar ℝ (supportEquiv w)).compAddMonoidHom H.subtype.toAddMonoidHom
  have he : ψ = 0 ↔ w ∈ orthogonal H := by
    have hs (b : Bool) : signVal b = 1 ↔ b = 0 := by
      change signVal b = 1 ↔ b = false
      cases b <;> norm_num
    simp only [AddChar.ext_iff, ψ, AddChar.compAddMonoidHom_apply, coe_chiChar,
      LinearMap.toAddMonoidHom_coe, Submodule.subtype_apply, supportEquiv_apply,
      ← signVal_dotProduct, AddChar.zero_apply, hs, Subtype.forall, mem_orthogonal,
      dotProduct_comm w]
  change 𝔼 x : H, ψ x = _
  have hn : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Fintype.expect_eq_sum_div_card, AddChar.sum_eq_ite, he, ite_div, div_self hn,
    zero_div]

/-- **Poisson summation** [O'Donnell, §3.3, p. 78][ODonnell2014]. The restriction to `H`
is `fun h : H => f h.val`. For a coset we first translate by the explicit representative `z`
[O'Donnell, Definitions 3.23 and 3.26][ODonnell2014]. Taking `z = 0` recovers the linear case. -/
theorem expect_add_submodule [Fintype H] (f : (ι → Bool) → ℝ) (z : ι → Bool) :
    𝔼 h : H, f (h.val + z) =
      ∑ S with supportEquiv.symm S ∈ orthogonal H, chi ℝ S z * fourierCoeff f S := by
  conv_lhs => arg 2; ext h; rw [← sum_fourierCoeff_mul_chi f]
  rw [expect_sum_comm, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  obtain ⟨w, rfl⟩ := supportEquiv.surjective S
  simp only [chi_add, ← mul_expect, ← expect_mul, expect_chi_submodule, Equiv.symm_apply_apply]
  split_ifs <;> simp [mul_comm]

private theorem sum_orthogonal (f : Finset ι → ℝ) [Fintype (orthogonal H)] :
    ∑ S with supportEquiv.symm S ∈ orthogonal H, f S =
      ∑ w : orthogonal H, f (supportEquiv w.val) := by
  rw [sum_filter, ← Equiv.sum_comp supportEquiv]
  simp only [Equiv.symm_apply_apply, ← sum_filter]
  exact sum_subtype _ (fun _ => mem_filter.trans (and_iff_right (mem_univ _))) _

variable [DecidablePred (· ∈ H)]

/-- **Density expansion** [O'Donnell, Propositions 3.11 and 3.12][ODonnell2014].
On the coset `H + a` the sum equals `2 ^ k` for `k = dim Hᗮ`, and elsewhere it vanishes.
At `a = 0` each character has coefficient one. -/
theorem sum_chi_mul_chi_orthogonal (a x : ι → Bool) :
    ∑ S with supportEquiv.symm S ∈ orthogonal H, chi ℝ S a * chi ℝ S x =
      if x + a ∈ H then (2 : ℝ) ^ finrank Bool (orthogonal H) else 0 := by
  classical
  have hc : (Fintype.card (orthogonal H) : ℝ) = 2 ^ finrank Bool (orthogonal H) := by
    rw [← Nat.card_eq_fintype_card, natCard_submodule_bool, Nat.cast_pow, Nat.cast_ofNat]
  have h := expect_chi_submodule (orthogonal H) (x + a)
  rw [Fintype.expect_eq_sum_div_card, orthogonal_orthogonal_bool, hc,
    div_eq_iff (pow_ne_zero _ two_ne_zero), ite_mul, one_mul, zero_mul] at h
  rw [sum_orthogonal]
  refine (sum_congr rfl fun w _ => ?_).trans (h.trans (by congr 1))
  rw [← chi_add, add_comm a x, supportEquiv_apply, supportEquiv_apply,
    ← signVal_dotProduct, ← signVal_dotProduct, dotProduct_comm]

/-- **Coset indicator coefficients** [O'Donnell, Propositions 3.11 and 3.12][ODonnell2014].
For codimension `k`, nonzero coefficients are signed multiples `±1 / 2 ^ k`, giving
`2 ^ (-k)` granularity. Taking `a = 0` gives the coefficients of a linear subspace. -/
theorem fourierCoeff_ite_add_mem (a : ι → Bool) (S : Finset ι) :
    fourierCoeff (fun x => if x + a ∈ H then (1 : ℝ) else 0) S =
      if supportEquiv.symm S ∈ orthogonal H then
        chi ℝ S a / 2 ^ finrank Bool (orthogonal H) else 0 := by
  let c (T : Finset ι) := if supportEquiv.symm T ∈ orthogonal H then
    chi ℝ T a / 2 ^ finrank Bool (orthogonal H) else 0
  have h (x : ι → Bool) : (if x + a ∈ H then (1 : ℝ) else 0) =
      ∑ T, c T * chi ℝ T x := by
    simp only [c, ite_mul, zero_mul, div_mul_eq_mul_div]
    rw [← sum_filter, ← sum_div, sum_chi_mul_chi_orthogonal, ite_div,
      div_self (pow_ne_zero _ two_ne_zero), zero_div]
  simp only [h]
  exact fourierCoeff_sum_mul_chi c S

end Orthogonal

variable [DecidablePred (· ∈ H)]

-- The three possible numerators in Proposition 3.12 give granularity in the integer form
-- of Definition 3.10, including the zero coefficients.
private example (a : ι → Bool) (S : Finset ι) :
    ∃ m : ℤ, fourierCoeff (fun x => if x + a ∈ H then (1 : ℝ) else 0) S =
      (m : ℝ) / 2 ^ finrank Bool (orthogonal H) := by
  classical
  rw [fourierCoeff_ite_add_mem, chi_eq_signVal_parityOn, signVal_eq_neg_one_pow]
  split_ifs
  · exact ⟨(-1) ^ (parityOn S a).toNat, by push_cast; rfl⟩
  · exact ⟨0, by simp⟩

/-- **Coset sparsity** [O'Donnell, Proposition 3.12][ODonnell2014]. The number of nonzero
Fourier coefficients is the cardinality of the orthogonal complement. -/
theorem card_filter_fourierCoeff_ite_add_mem_ne_zero (a : ι → Bool) :
    #{S | fourierCoeff (fun x => if x + a ∈ H then (1 : ℝ) else 0) S ≠ 0} =
      2 ^ finrank Bool (orthogonal H) := by
  classical
  have hs (S : Finset ι) : chi ℝ S a ≠ 0 := abs_pos.mp (by rw [abs_chi]; exact one_pos)
  have hc := sum_orthogonal H (fun _ => (1 : ℝ))
  rw [sum_const, sum_const, card_univ, ← Nat.card_eq_fintype_card, natCard_submodule_bool,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at hc
  simp only [fourierCoeff_ite_add_mem, ne_eq, ite_eq_right_iff, div_eq_zero_iff,
    hs, pow_ne_zero _ (two_ne_zero : (2 : ℝ) ≠ 0), or_self, imp_false, not_not]
  exact_mod_cast hc

/-- **Coset spectral one-norm** [O'Donnell, Proposition 3.12][ODonnell2014]. -/
theorem sum_abs_fourierCoeff_ite_add_mem (a : ι → Bool) :
    ∑ S, |fourierCoeff (fun x => if x + a ∈ H then (1 : ℝ) else 0) S| = 1 := by
  classical
  simp only [fourierCoeff_ite_add_mem, apply_ite abs, abs_div, abs_chi, abs_zero,
    abs_pow, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  rw [← sum_filter, sum_orthogonal H, sum_const, card_univ, ← Nat.card_eq_fintype_card,
    natCard_submodule_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_one_div, div_self (pow_ne_zero _ two_ne_zero)]

/-- **Coset spectral maximum** [O'Donnell, Proposition 3.12][ODonnell2014]. The empty mask
attains the largest coefficient magnitude, the density of the coset. -/
theorem isGreatest_abs_fourierCoeff_ite_add_mem (a : ι → Bool) :
    IsGreatest (Set.range fun S =>
      |fourierCoeff (fun x => if x + a ∈ H then (1 : ℝ) else 0) S|)
      (1 / 2 ^ finrank Bool (orthogonal H)) := by
  classical
  constructor
  · refine ⟨supportEquiv 0, ?_⟩
    dsimp only
    rw [fourierCoeff_ite_add_mem, Equiv.symm_apply_apply, ite_eq_left (Submodule.zero_mem _),
      abs_div, abs_chi, abs_pow, abs_of_pos zero_lt_two]
  · rintro _ ⟨S, rfl⟩
    dsimp only
    rw [fourierCoeff_ite_add_mem]
    split_ifs
    · rw [abs_div, abs_chi, abs_pow, abs_of_pos zero_lt_two]
    · rw [abs_zero]
      exact div_nonneg zero_le_one (pow_nonneg zero_le_two _)

end Cslib.BitString
