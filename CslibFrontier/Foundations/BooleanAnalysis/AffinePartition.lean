/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Foundations.BooleanAnalysis.Subspace
import CslibFrontier.Foundations.BooleanAnalysis.Subcube
import CslibFrontier.Foundations.BooleanAnalysis.SpectralNorm

/-!
# Affine subspace partitions of the Boolean cube

## Main definitions

* `AffinePartition f α` describes a partition into cosets indexed by `α`, each
  monochromatic for `f`. Its size is `Fintype.card α`.
* `AffinePartition.codim` measures the codimension of a cell.
* `AffinePartition.IsSubcube` specializes the partition to coordinate restrictions.

## Main results

* `AffinePartition.sum_abs_fourierCoeff_le` and `AffinePartition.card_support_le`
  bound the spectral norm and support of a function constant on each cell.
* `AffinePartition.exists_fourierCoeff_eq_intCast_div` gives integer granularity.
* `AffinePartition.IsSubcube.fourierCoeff_eq_zero` bounds degree for subcubes.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 3.26.
-/

public section

namespace Cslib.BitString

open Finset Module

variable {ι α β : Type*}

/-- A partition of the binary cube by affine subspaces on each of which `f` is constant. -/
structure AffinePartition (f : (ι → Bool) → β) (α : Type*) where
  /-- A representative of each cell. -/
  center : α → ι → Bool
  /-- The translation subspace of each cell. -/
  direction : α → Submodule Bool (ι → Bool)
  /-- Every input lies in exactly one coset. -/
  cover : ∀ x, ∃! i, x + center i ∈ direction i
  /-- The value on a cell is its value at the representative. -/
  constant : ∀ i x, x + center i ∈ direction i → f x = f (center i)

namespace AffinePartition

variable {f : (ι → Bool) → β} (P : AffinePartition f α)

/-- A partition into subcubes of codimension at most `k`: each cell fixes at most
`k` coordinates, and imposes no further conditions. -/
@[expose] def IsSubcube (k : ℕ) : Prop :=
  ∀ i, ∃ K : Finset ι, #K ≤ k ∧
    ∀ x, x + P.center i ∈ P.direction i ↔ ∀ j ∈ K, x j = P.center i j

variable [Fintype ι]

/-- Dimension of the orthogonal complement, equal to the ambient dimension minus
the dimension of the translation subspace. -/
@[expose] noncomputable def codim (i : α) := finrank Bool (orthogonal (P.direction i))

open scoped Classical in
private noncomputable def indicator (i : α) (x : ι → Bool) : ℝ :=
  if x + P.center i ∈ P.direction i then 1 else 0

omit [Fintype ι] in
/-- Distinct cells have different representatives. -/
theorem center_injective : Function.Injective P.center := by
  intro i j h
  have hz : P.center j + P.center j = 0 := by
    ext a
    simp only [Pi.add_apply, Pi.zero_apply, Bool.add_eq_xor]
    cases P.center j a <;> rfl
  exact (P.cover (P.center j)).unique (by rw [h, hz]; exact Submodule.zero_mem _)
    (by rw [hz]; exact Submodule.zero_mem _)

variable [Fintype α] [DecidableEq ι] {k : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem expansion (g : β → ℝ) :
    (fun x => g (f x)) = fun x => ∑ i, g (f (P.center i)) * P.indicator i x := by
  classical
  funext x
  obtain ⟨i, hi, hu⟩ := P.cover x
  rw [sum_eq_single i]
  · rw [indicator, ite_eq_left hi, mul_one, P.constant i x hi]
  · intro j _ hj
    rw [indicator, ite_eq_right (fun h => hj (hu _ h)), mul_zero]
  · simp

include P in
/-- Each affine cell contributes at most its absolute label to the spectral one-norm. -/
theorem sum_abs_fourierCoeff_le (g : β → ℝ) {B : ℝ} (h : ∀ x, |g (f x)| ≤ B) :
    ∑ S, |fourierCoeff (fun x => g (f x)) S| ≤ B * Fintype.card α := by
  classical
  rw [P.expansion g]
  refine (sum_abs_fourierCoeff_sum_mul_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : α, B := sum_le_sum fun i _ => by
      unfold indicator
      rw [sum_abs_fourierCoeff_ite_add_mem, mul_one]
      exact h _
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- At most `2^k` coefficients per cell can contribute to the expansion. -/
theorem card_support_le (g : β → ℝ) (hk : ∀ i, P.codim i ≤ k) :
    #{S | fourierCoeff (fun x => g (f x)) S ≠ 0} ≤ Fintype.card α * 2 ^ k := by
  classical
  let D := fun i => univ.filter fun S => fourierCoeff (P.indicator i) S ≠ 0
  have hsub : (univ.filter fun S => fourierCoeff (fun x => g (f x)) S ≠ 0) ⊆
      univ.biUnion D := by
    intro S hS
    rw [mem_filter, P.expansion g, fourierCoeff_sum_mul] at hS
    obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hS.2
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, right_ne_zero_of_mul hne⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _i : α, 2 ^ k := sum_le_sum fun i _ => by
      unfold D indicator
      rw [card_filter_fourierCoeff_ite_add_mem_ne_zero]
      exact Nat.pow_le_pow_right (by decide) (hk i)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

omit [Fintype α] in
/-- Subcube partitions preserve the degree bound. -/
theorem IsSubcube.fourierCoeff_eq_zero {P : AffinePartition f α} (h : P.IsSubcube k)
    (g : β → ℝ) {S : Finset ι} (hs : k < #S) :
    fourierCoeff (fun x => g (f x)) S = 0 := by
  classical
  let := Fintype.ofInjective P.center P.center_injective
  rw [P.expansion g, fourierCoeff_sum_mul]
  refine sum_eq_zero fun i _ => ?_
  obtain ⟨K, hk, he⟩ := h i
  have hnot : ¬ S ⊆ K := fun hsub => hs.not_ge ((card_le_card hsub).trans hk)
  unfold indicator
  simp only [he, fourierCoeff_ite_forall_mem_eq, ite_eq_right hnot, mul_zero]

omit [Fintype α] in
private theorem indicator_empty (i : α) :
    fourierCoeff (P.indicator i) ∅ = 1 / (2 : ℝ) ^ P.codim i := by
  classical
  have hz : (supportEquiv (ι := ι)).symm ∅ = 0 := by ext; simp [show (0 : Bool) = false from rfl]
  unfold indicator
  rw [fourierCoeff_ite_add_mem, hz, ite_eq_left (Submodule.zero_mem _), chi_empty]
  rfl

omit [Fintype α] [DecidableEq ι] in
/-- The affine codimension agrees with the number of fixed coordinates. -/
theorem IsSubcube.codim_le {P : AffinePartition f α} (h : P.IsSubcube k) (i : α) :
    P.codim i ≤ k := by
  classical
  obtain ⟨K, hk, hK⟩ := h i
  have he := P.indicator_empty i
  unfold indicator at he
  simp only [hK, fourierCoeff_ite_forall_mem_eq, empty_subset, ite_true, chi_empty] at he
  rw [one_div, one_div, inv_inj] at he
  exact (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective he ▸ hk

omit [DecidableEq ι] in
/-- The cells have mass at least `2^(-k)`, so there are at most `2^k` of them. -/
theorem card_le_two_pow (hk : ∀ i, P.codim i ≤ k) : Fintype.card α ≤ 2 ^ k := by
  classical
  have he := congrArg (fun F => fourierCoeff F ∅) (P.expansion fun _ => (1 : ℝ))
  simp only [fourierCoeff_const, ite_true, fourierCoeff_sum_mul, indicator_empty] at he
  simp only [one_mul] at he
  have hle : ∑ _i : α, 1 / (2 : ℝ) ^ k ≤ 1 := by
    refine le_trans ?_ he.ge
    exact sum_le_sum fun i _ => one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (hk i))
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    div_le_iff₀ (by positivity), one_mul] at hle
  exact_mod_cast hle

omit [Fintype α] in
/-- Integer-valued functions on partitions of codimension at most `k` have
`2^(-k)`-granular Fourier coefficients. -/
theorem exists_fourierCoeff_eq_intCast_div (g : β → ℤ)
    (hk : ∀ i, P.codim i ≤ k) (S : Finset ι) :
    ∃ z : ℤ, fourierCoeff (fun x => (g (f x) : ℝ)) S = z / 2 ^ k := by
  classical
  let := Fintype.ofInjective P.center P.center_injective
  have hz (i : α) : ∃ z : ℤ,
      fourierCoeff (P.indicator i) S * 2 ^ k = (z : ℝ) := by
    unfold indicator
    rw [fourierCoeff_ite_add_mem]
    split
    · change ∃ z : ℤ, chi ℝ S (P.center i) / 2 ^ P.codim i * 2 ^ k = (z : ℝ)
      rw [show (2 : ℝ) ^ k = 2 ^ P.codim i * 2 ^ (k - P.codim i) by
        rw [← pow_add, Nat.add_sub_of_le (hk i)], ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (abs_chi S (P.center i)) with h | h
      · exact ⟨2 ^ (k - P.codim i), by simp [h]⟩
      · exact ⟨-(2 ^ (k - P.codim i)), by simp [h]⟩
    · exact ⟨0, by simp⟩
  choose z hz' using hz
  refine ⟨∑ i, g (f (P.center i)) * z i, ?_⟩
  rw [P.expansion (fun b => (g b : ℝ)), fourierCoeff_sum_mul, eq_div_iff (by positivity), sum_mul]
  simp only [mul_assoc, hz', Int.cast_sum, Int.cast_mul]

end AffinePartition

end Cslib.BitString
