/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# Granularity from Fourier sparsity

To isolate a frequency, add a signed translate. Some translation cancels at least half
the support while doubling the desired coefficient. For signs the first sum is even.

## Main results

* `Cslib.BitString.exists_expect_hyperplane_eq_fourierCoeff` preserves a chosen coefficient.
* `Cslib.BitString.exists_fourierCoeff_signVal_eq_intCast_div_of_sparsity` bounds denominators.
* `Cslib.BitString.card_fourierCoeff_signVal_notMem` excludes six support sizes.

## References

* [P. Gopalan, R. O'Donnell, R. A. Servedio, A. Shpilka and K. Wimmer,
  *Testing Fourier Dimensionality and Sparsity*][GopalanODonnellServedioShpilkaWimmer2011],
  §8.1, Theorem 8.1 and the hyperplane restriction argument in its proof. The subsequent
  Parseval consequence rules out support sizes 2, 3, 5, 6 and 7.
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 3.32(a)–(c)
  and the notes on p. 92. Part (c) also asks to exclude support size 9.
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*}

private theorem chi_cases (S : Finset ι) (x : ι → Bool) :
    chi ℝ S x = 1 ∨ chi ℝ S x = -1 :=
  (abs_eq zero_le_one).mp (abs_chi ..)

variable [Fintype ι] [DecidableEq ι]

/-- **Preserving a coefficient on a hyperplane** [O'Donnell, Exercise 3.32(a)][ODonnell2014].
On the kernel of the nonempty mask `B`, the restriction of the character indexed by `S`
witnesses the desired coefficient. -/
theorem exists_expect_hyperplane_eq_fourierCoeff (f : (ι → Bool) → ℝ)
    (hs : #{S | fourierCoeff f S ≠ 0} < 2 ^ Fintype.card ι)
    (S : Finset ι) (hS : fourierCoeff f S ≠ 0) :
    ∃ B : Finset ι, B ≠ ∅ ∧
      (𝔼 x with chi ℝ B x = 1, f x * chi ℝ S x) = fourierCoeff f S := by
  obtain ⟨T, hT⟩ : ∃ T, fourierCoeff f T = 0 := by
    by_contra! h
    simp [h, Fintype.card_finset] at hs
  let B := symmDiff T S
  have hb : B ≠ ∅ := by
    simp only [B, ← bot_eq_empty, ne_eq, symmDiff_eq_bot]
    exact fun e => hS (e ▸ hT)
  refine ⟨B, hb, ?_⟩
  have he (g : (ι → Bool) → ℝ) :
      2 * (∑ x with chi ℝ B x = 1, g x) = (∑ x, g x) + ∑ x, chi ℝ B x * g x := by
    rw [sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases chi_cases B x with h | h <;> norm_num [h]
    ring
  have hc := he (fun _ => 1)
  have hχ := expect_chi B
  rw [ite_eq_right hb, Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hχ
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, card_univ] at hc
  simp only [mul_one, hχ.resolve_right (by positivity), add_zero] at hc
  have hχf := fourierCoeff_chi_mul B f S
  rw [show symmDiff B S = T from symmDiff_symmDiff_cancel_right _ _, hT, fourierCoeff,
    Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hχf
  simp only [mul_assoc] at hχf
  have hg := he (fun x => f x * chi ℝ S x)
  rw [hχf.resolve_right (by positivity), add_zero] at hg
  rw [expect_eq_sum_div_card, fourierCoeff, Fintype.expect_eq_sum_div_card, ← hc, ← hg,
    mul_div_mul_left _ _ two_ne_zero]

omit [Fintype ι] [DecidableEq ι] in
private theorem exists_half_agree [Finite ι] (F : Finset (Finset ι)) (S : Finset ι) (hS : S ∈ F)
    (hs : 1 < #F) : ∃ x : ι → Bool, 2 * #{T ∈ F | chi ℝ T x = chi ℝ S x} ≤ #F := by
  classical
  let := Fintype.ofFinite ι
  let A (x : ι → Bool) := F.filter fun T => chi ℝ T x = chi ℝ S x
  have he (x : ι → Bool) :
      2 * (#(A x) : ℝ) = ∑ T ∈ F, (1 + chi ℝ T x * chi ℝ S x) := by
    rw [show (#(A x) : ℝ) = ∑ _T ∈ A x, (1 : ℝ) by simp]
    unfold A
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    rcases chi_cases T x with ht | ht <;> rcases chi_cases S x with h | h <;> norm_num [ht, h]
  have hm : (𝔼 x, 2 * (#(A x) : ℝ)) = #F + (1 : ℝ) := by
    simp_rw [he]
    rw [expect_sum_comm]
    simp only [expect_add_distrib, Fintype.expect_const, expect_chi_mul_chi,
      sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_ite_eq', hS, ite_true]
  by_contra! hn
  have hlt : (#F : ℝ) + 1 < 𝔼 x, 2 * (#(A x) : ℝ) := by
    apply lt_expect
    · intro x _
      exact_mod_cast Nat.succ_le_of_lt (hn x)
    · refine ⟨0, mem_univ _, ?_⟩
      have ha : A 0 = F := by simp [A]
      rw [ha]
      exact_mod_cast (show #F + 1 < 2 * #F by omega)
  rw [hm] at hlt
  exact lt_irrefl _ hlt

private theorem exists_signed_translate (f : (ι → Bool) → ℝ) (S : Finset ι)
    (hS : fourierCoeff f S ≠ 0) (hs : 1 < #{T | fourierCoeff f T ≠ 0}) (c : ℝ) :
    ∃ z, let g := fun x => c * (f x + chi ℝ S z * f (x + z))
         fourierCoeff g S = c * (2 * fourierCoeff f S) ∧
           2 * #{T | fourierCoeff g T ≠ 0} ≤ #{T | fourierCoeff f T ≠ 0} := by
  obtain ⟨z, hz⟩ := exists_half_agree _ S (mem_filter.mpr ⟨mem_univ _, hS⟩) hs
  refine ⟨z, ?_, ?_⟩
  · rw [fourierCoeff_const_mul, fourierCoeff_add, fourierCoeff_const_mul,
      fourierCoeff_comp_add, ← mul_assoc, chi_mul_self, one_mul, two_mul]
  · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hz
    intro T hT
    rw [mem_filter, fourierCoeff_const_mul, fourierCoeff_add, fourierCoeff_const_mul,
      fourierCoeff_comp_add] at hT
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun e => hT.2 (by simp [e])⟩, ?_⟩
    rcases chi_cases S z with h | h <;> rcases chi_cases T z with h' | h' <;>
      simp_all only [one_mul, neg_one_mul, add_neg_cancel, mul_zero, ne_eq,
        not_true_eq_false, and_false]

private theorem int_of_single_frequency (f : (ι → Bool) → ℝ) (hf : ∀ x, ∃ m : ℤ, f x = m)
    (hs : #{T | fourierCoeff f T ≠ 0} ≤ 1) (S : Finset ι) (hS : fourierCoeff f S ≠ 0) :
    ∃ m : ℤ, fourierCoeff f S = m := by
  obtain ⟨m, hm⟩ := hf 0
  refine ⟨m, ?_⟩
  rw [← hm, ← sum_fourierCoeff_mul_chi f 0, sum_eq_single S]
  · rw [chi_zero, mul_one]
  · intro T _ h
    have ht : fourierCoeff f T = 0 := by
      by_contra hn
      exact h (card_le_one.mp hs T (mem_filter.mpr ⟨mem_univ _, hn⟩)
        S (mem_filter.mpr ⟨mem_univ _, hS⟩))
    rw [ht, zero_mul]
  · simp

/-- For integer-valued functions, support size below `2^(k+1)` suffices for
`2^(-k)` granularity. -/
theorem exists_fourierCoeff_eq_intCast_of_card_lt (k : ℕ) (f : (ι → Bool) → ℝ)
    (hf : ∀ x, ∃ m : ℤ, f x = m)
    (hs : #{T | fourierCoeff f T ≠ 0} < 2 ^ (k + 1)) (S : Finset ι) :
    ∃ m : ℤ, 2 ^ k * fourierCoeff f S = m := by
  induction k generalizing f with
  | zero =>
    by_cases hS : fourierCoeff f S = 0
    · exact ⟨0, by simp [hS]⟩
    rw [pow_zero, one_mul]
    exact int_of_single_frequency f hf (by omega) S hS
  | succ k ih =>
    by_cases hS : fourierCoeff f S = 0
    · exact ⟨0, by simp [hS]⟩
    by_cases h : #{T | fourierCoeff f T ≠ 0} ≤ 1
    · obtain ⟨m, hm⟩ := int_of_single_frequency f hf h S hS
      refine ⟨2 ^ (k + 1) * m, ?_⟩
      rw [hm]
      push_cast
      rfl
    obtain ⟨z, hz, hc⟩ := exists_signed_translate f S hS (lt_of_not_ge h) 1
    rw [pow_succ] at hs
    rw [one_mul] at hz
    rw [pow_succ, mul_assoc, ← hz]
    refine ih _ (fun x => ?_) (by omega)
    obtain ⟨a, ha⟩ := hf x
    obtain ⟨b, hb⟩ := hf (x + z)
    rcases chi_cases S z with he | he
    · exact ⟨a + b, by simp [ha, hb, he]⟩
    · exact ⟨a - b, by simp [ha, hb, he, sub_eq_add_neg]⟩

/-- **Granularity from sparsity** [O'Donnell, Exercise 3.32(b)][ODonnell2014].
When `s > 1` the denominator is `2^(⌊log₂ s⌋-1)`. This also yields denominator one
for a single character. -/
theorem exists_fourierCoeff_signVal_eq_intCast_div_of_sparsity
    (f : (ι → Bool) → Bool) (S : Finset ι) :
    let s := #{T | fourierCoeff (fun x => signVal (f x)) T ≠ 0}
    ∃ m : ℤ, fourierCoeff (fun x => signVal (f x)) S = m / 2 ^ (Nat.log 2 s - 1) := by
  intro s
  let g := fun x => signVal (f x)
  by_cases hS : fourierCoeff g S = 0
  · exact ⟨0, by rw [Int.cast_zero, zero_div]; exact hS⟩
  by_cases h : s ≤ 1
  · have hg (x) : ∃ m : ℤ, g x = m := by
      cases hx : f x
      · exact ⟨1, by simp [g, hx]⟩
      · exact ⟨-1, by simp [g, hx]⟩
    obtain ⟨m, hm⟩ := int_of_single_frequency g hg h S hS
    have he : Nat.log 2 s - 1 = 0 := by
      have := Nat.log_le_self 2 s
      omega
    exact ⟨m, by rw [he, pow_zero, div_one]; exact hm⟩
  obtain ⟨z, hz, hc⟩ := exists_signed_translate g S hS (lt_of_not_ge h) (1 / 2)
  rw [← mul_assoc, show (1 : ℝ) / 2 * 2 = 1 by norm_num, one_mul] at hz
  change ∃ m : ℤ, fourierCoeff g S = _
  rw [← hz]
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s / 2)
  rw [Nat.log_div_base] at hlt
  have hc' := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    ((mul_comm _ _).trans_le hc)
  have hi (x) : ∃ m : ℤ, 1 / 2 * (g x + chi ℝ S z * g (x + z)) = m := by
    refine ⟨if g x = chi ℝ S z * g (x + z) then (-1 : ℤ) ^ (f x).toNat else 0, ?_⟩
    rcases chi_cases S z with he | he <;> cases ha : f x <;> cases hb : f (x + z) <;>
      norm_num [g, ha, hb, he]
  obtain ⟨m, hm⟩ := exists_fourierCoeff_eq_intCast_of_card_lt _ _ hi
    (lt_of_le_of_lt hc' hlt) S
  exact ⟨m, (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans hm)⟩

-- Each nonzero square contributes one plus either a multiple of three or at least eight.
private theorem sum_sq_excess {α : Type*} (F : Finset α) (m : α → ℤ)
    (hm : ∀ a ∈ F, m a ≠ 0) :
    (∃ k : ℕ, ∑ a ∈ F, m a ^ 2 = (#F : ℤ) + 3 * k) ∨ (#F : ℤ) + 8 ≤ ∑ a ∈ F, m a ^ 2 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact .inl ⟨0, by simp⟩
  | @insert a F ha ih =>
    rw [forall_mem_insert] at hm
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have h : m a ^ 2 = 1 ∨ m a ^ 2 = 4 ∨ 9 ≤ m a ^ 2 := by
      by_cases h : m a = 1 ∨ m a = -1 ∨ m a = 2 ∨ m a = -2
      · rcases h with h | h | h | h <;> norm_num [h]
      · right
        right
        rcases (show 3 ≤ m a ∨ m a ≤ -3 by omega) with h | h <;> nlinarith
    rcases ih hm.2 with ⟨k, hk⟩ | hk
    · rcases h with h | h | h
      · exact .inl ⟨k, by omega⟩
      · exact .inl ⟨k + 1, by omega⟩
      · exact .inr (by omega)
    · exact .inr (by omega)

/-- **Forbidden Fourier sparsities** [O'Donnell, Exercise 3.32(c)][ODonnell2014].
Clearing the denominator in Parseval gives a sum of nonzero integer squares.
In particular, nine such squares cannot sum to sixteen. -/
theorem card_fourierCoeff_signVal_notMem (f : (ι → Bool) → Bool) :
    #{S | fourierCoeff (fun x => signVal (f x)) S ≠ 0} ∉ ({2, 3, 5, 6, 7, 9} : Finset ℕ) := by
  let g := fun x => signVal (f x)
  let F := univ.filter fun S => fourierCoeff g S ≠ 0
  let d := Nat.log 2 #F - 1
  choose m hm using exists_fourierCoeff_signVal_eq_intCast_div_of_sparsity f
  change ∀ S, fourierCoeff g S = (m S : ℝ) / 2 ^ d at hm
  have hn (S) (hS : S ∈ F) : m S ≠ 0 := fun h =>
    (mem_filter.mp hS).2 (by rw [hm, h, Int.cast_zero, zero_div])
  have he : (∑ S ∈ F, m S ^ 2) = ((2 : ℤ) ^ d) ^ 2 := by
    have hp : ∑ S ∈ F, (fourierCoeff g S) ^ 2 = 1 := by
      unfold F
      rw [sum_filter_of_ne fun _ _ h => mt (fun e => by rw [e, zero_pow (by decide)]) h]
      exact sum_fourierCoeff_sq_signVal f
    simp only [hm, div_pow, ← sum_div] at hp
    rw [div_eq_iff (by positivity), one_mul] at hp
    exact_mod_cast hp
  have hs := sum_sq_excess F m hn
  rw [he] at hs
  have hc : ∀ n ∈ ({2, 3, 5, 6, 7, 9} : Finset ℕ),
      ((2 : ℤ) ^ (Nat.log 2 n - 1)) ^ 2 < n ∨
      ((2 : ℤ) ^ (Nat.log 2 n - 1)) ^ 2 = n + 7 := by decide
  intro h
  have hh := hc #F h
  unfold d at hs
  rcases hs with ⟨k, hk⟩ | hs <;> omega

end Cslib.BitString
