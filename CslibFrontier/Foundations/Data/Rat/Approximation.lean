/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Matthew Doty, Alexandre Rademaker
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Rat/Cast/Order.lean`)

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Defs
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Farey spacing and uniqueness of rational approximation

Elementary Diophantine separation bounds for distinct rational numbers (`1 / (q.den * r.den)` and
`1 / N ^ 2`) and uniqueness of rational and coprime-fraction approximations within `1 / (2 N ^ 2)`
of any real number `α`. These bounds underlie unique continued-fraction recovery in quantum period
and order finding ([Arora and Barak][AroraBarak07], Chapter 20, Exercises 7 and 11).

The unimodular-spacing bound rules out other bounded-denominator fractions between the endpoints
in `Data.Rat.LimitDenominator`.

## Main results

* `exists_nat_div_nat_btwn`: a fraction of naturals between two values `a < b` with `0 < b`.
* `Nat.mul_add_mul_le_mul_iff_div_mul_le_sub`: a natural comparison for a rational threshold.
* `Rat.add_le_den_of_lt_of_lt`: a rational strictly between unimodular fractions `a / b < c / d`
  has denominator at least `b + d`.
* `Rat.one_div_mul_den_le_abs_sub`: two distinct rationals `q ≠ r` satisfy
  `1 / (q.den * r.den) ≤ |q - r|`.
* `Rat.one_div_sq_le_abs_sub_of_den_le`, `Rat.one_div_sq_lt_abs_sub_of_den_le_of_den_lt`: separation
  by `1 / N ^ 2` (weak and strict) for distinct rationals with denominators at most `N`.
* `Rat.eq_of_den_le_of_abs_sub_lt`, `Rat.eq_of_den_lt_of_abs_sub_le`: uniqueness of a rational
  approximation with denominator `≤ N` (or `< N`) within `1 / (2 N ^ 2)` of any real `α`
  ([Arora and Barak][AroraBarak07], Chapter 20, Exercise 7).
* `Rat.eq_of_coprime_of_abs_div_sub_lt`: separation lemma proving pairwise uniqueness of two
  coprime pairs `(j₁, r₁)`, `(j₂, r₂)` with `0 < r₁, r₂ ≤ N` from
  `|j₁ / r₁ - j₂ / r₂| < 1 / N ^ 2`, used in the setting of [Arora and Barak][AroraBarak07],
  Chapter 20, Exercise 11 (which asks for polynomial-time recovery of a coprime pair with
  numerator and denominator at most `N` from a bit prefix).
* `Rat.eq_of_coprime_of_abs_sub_div_lt`: uniqueness of a coprime pair `(j, r)` with `0 < r ≤ N`
  within `1 / (2 N ^ 2)` of any real `α` (the uniqueness part of
  [Arora and Barak][AroraBarak07], Chapter 20, Exercises 7 and 11).

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, draft of
  2007-01-08][AroraBarak07]
-/

public section

/-- If `a < b` and `0 < b`, there is a fraction of natural numbers strictly between `a` and
`b`. -/
theorem exists_nat_div_nat_btwn {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] {a b : K} (hb : 0 < b) (hab : a < b) :
    ∃ p q : ℕ, 0 < q ∧ a < (p : K) / q ∧ (p : K) / q < b := by
  by_cases ha : 0 ≤ a
  · obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
    have hr : 0 ≤ r := Rat.cast_nonneg.mp (ha.trans har.le)
    have he : (r : K) = (r.num.toNat : K) / r.den := by
      conv_lhs => rw [Rat.cast_def, ← Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr), Int.cast_natCast]
    rw [he] at har hrb
    exact ⟨r.num.toNat, r.den, r.den_pos, har, hrb⟩
  · refine ⟨0, 1, Nat.one_pos, ?_, ?_⟩
    · rw [Nat.cast_zero, zero_div]
      exact not_le.mp ha
    · rw [Nat.cast_zero, zero_div]
      exact hb

/-- A threshold comparison with a positive natural denominator can be decided on naturals
by clearing the denominator and moving the subtracted term to the left. -/
theorem Nat.mul_add_mul_le_mul_iff_div_mul_le_sub {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b n u : ℕ} (hb : 0 < b) :
    a * n + b * u ≤ b * n ↔ (a : K) / b * n ≤ (n : K) - u := by
  rw [← Nat.cast_le (α := K), Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hb), sub_mul, le_sub_iff_add_le]
  simp only [mul_comm (n : K) (b : K), mul_comm (u : K) (b : K)]

namespace Rat

/-- **Farey spacing.** A rational strictly between fractions `a / b < c / d` with
`c * b - a * d = 1` has denominator at least `b + d`. -/
theorem add_le_den_of_lt_of_lt {a c : ℤ} {b d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hdet : c * b - a * d = 1) {s : ℚ} (h₁ : (a : ℚ) / b < s) (h₂ : s < (c : ℚ) / d) :
    b + d ≤ s.den := by
  have hD : (0 : ℚ) < s.den := Nat.cast_pos.2 s.den_pos
  rw [← Rat.num_div_den s] at h₁ h₂
  rw [div_lt_div_iff₀ (Nat.cast_pos.2 hb) hD] at h₁
  rw [div_lt_div_iff₀ hD (Nat.cast_pos.2 hd)] at h₂
  have h₁' : a * s.den < s.num * b := by exact_mod_cast h₁
  have h₂' : s.num * d < c * s.den := by exact_mod_cast h₂
  have e : (s.den : ℤ) = b * (c * s.den - s.num * d) + d * (s.num * b - a * s.den) := by
    linear_combination (-(s.den : ℤ)) * hdet
  have : (b : ℤ) + d ≤ s.den := by nlinarith
  exact_mod_cast this

/-- Two distinct rational numbers `q ≠ r` are separated by at least `1 / (q.den * r.den)`. -/
theorem one_div_mul_den_le_abs_sub {q r : ℚ} (hne : q ≠ r) :
    (1 : ℝ) / ((q.den : ℝ) * r.den) ≤ |(q : ℝ) - r| := by
  have hpos := mul_pos (Nat.cast_pos.2 q.den_pos : (0 : ℝ) < q.den) (Nat.cast_pos.2 r.den_pos)
  have hident : ((q : ℝ) - r) * ((q.den : ℝ) * r.den) =
      ((q.num * (r.den : ℤ) - r.num * (q.den : ℤ) : ℤ) : ℝ) := by
    rw [Rat.cast_def q, Rat.cast_def r]
    push_cast
    field_simp
  rw [div_le_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, hident, ← Int.cast_abs]
  refine mod_cast Int.one_le_abs fun hz => hne ?_
  rw [← Rat.num_div_den q, ← Rat.num_div_den r,
    div_eq_div_iff (Nat.cast_ne_zero.2 q.den_nz) (Nat.cast_ne_zero.2 r.den_nz)]
  exact_mod_cast sub_eq_zero.1 hz

/-- Two distinct rational numbers with denominators at most `N` are separated by at least
`1 / N ^ 2`. -/
theorem one_div_sq_le_abs_sub_of_den_le {q r : ℚ} {N : ℕ} (hq : q.den ≤ N)
    (hr : r.den ≤ N) (hne : q ≠ r) : (1 : ℝ) / (N : ℝ) ^ 2 ≤ |(q : ℝ) - r| := by
  refine (one_div_le_one_div_of_le (mul_pos (Nat.cast_pos.2 q.den_pos) (Nat.cast_pos.2 r.den_pos))
    ?_).trans (one_div_mul_den_le_abs_sub hne)
  rw [sq]
  exact mul_le_mul (Nat.cast_le.2 hq) (Nat.cast_le.2 hr) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Two distinct rational numbers with denominators `q.den ≤ N` and `r.den < N` are strictly more
than `1 / N ^ 2` apart ([Arora and Barak][AroraBarak07], Chapter 20, Exercises 7 and 11). -/
theorem one_div_sq_lt_abs_sub_of_den_le_of_den_lt {q r : ℚ} {N : ℕ} (hq : q.den ≤ N)
    (hr : r.den < N) (hne : q ≠ r) : (1 : ℝ) / (N : ℝ) ^ 2 < |(q : ℝ) - r| := by
  refine (one_div_lt_one_div_of_lt (mul_pos (Nat.cast_pos.2 q.den_pos) (Nat.cast_pos.2 r.den_pos))
    ?_).trans_le (one_div_mul_den_le_abs_sub hne)
  rw [sq]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (Nat.cast_le.2 hq) (Nat.cast_lt.2 hr)
    (Nat.cast_nonneg _) (Nat.cast_pos.2 (q.den_pos.trans_le hq))

/-- **Uniqueness of rational approximation within `1 / (2 N ^ 2)`**
([Arora and Barak][AroraBarak07], Chapter 20, Exercise 7): for any real `α` and `N : ℕ`, at most
one rational `q` with `q.den ≤ N` satisfies `|α - q| < 1 / (2 * N ^ 2)`. -/
theorem eq_of_den_le_of_abs_sub_lt {α : ℝ} {q r : ℚ} {N : ℕ} (hq : q.den ≤ N)
    (hr : r.den ≤ N) (hαq : |α - q| < 1 / (2 * (N : ℝ) ^ 2))
    (hαr : |α - r| ≤ 1 / (2 * (N : ℝ) ^ 2)) : q = r := by
  by_contra hne
  have hsep := one_div_sq_le_abs_sub_of_den_le hq hr hne
  have htri : |(q : ℝ) - r| ≤ |α - q| + |α - r| := abs_sub_comm α q ▸ abs_sub_le (q : ℝ) α r
  have hsum : 1 / (2 * (N : ℝ) ^ 2) + 1 / (2 * (N : ℝ) ^ 2) = 1 / (N : ℝ) ^ 2 := by ring
  linarith

/-- **Uniqueness of rational approximation with one denominator `< N`**
([Arora and Barak][AroraBarak07], Chapter 20, Exercise 7): for any real `α` and `N : ℕ`, if
`q.den ≤ N` and `r.den < N` both lie within `1 / (2 * N ^ 2)` of `α`, then `q = r`. -/
theorem eq_of_den_lt_of_abs_sub_le {α : ℝ} {q r : ℚ} {N : ℕ} (hq : q.den ≤ N)
    (hr : r.den < N) (hαq : |α - q| ≤ 1 / (2 * (N : ℝ) ^ 2))
    (hαr : |α - r| ≤ 1 / (2 * (N : ℝ) ^ 2)) : q = r := by
  by_contra hne
  have hsep := one_div_sq_lt_abs_sub_of_den_le_of_den_lt hq hr hne
  have htri : |(q : ℝ) - r| ≤ |α - q| + |α - r| := abs_sub_comm α q ▸ abs_sub_le (q : ℝ) α r
  have hsum : 1 / (2 * (N : ℝ) ^ 2) + 1 / (2 * (N : ℝ) ^ 2) = 1 / (N : ℝ) ^ 2 := by ring
  linarith

/-- **Separation lemma for coprime fractions with denominators at most `N`**: if `(j₁, r₁)` and
`(j₂, r₂)` are coprime pairs of natural numbers with `0 < r₁ ≤ N`, `0 < r₂ ≤ N`, and
`|j₁ / r₁ - j₂ / r₂| < 1 / N ^ 2`, then `j₁ = j₂` and `r₁ = r₂`. This proves pairwise uniqueness
from a distance bound, used in the setting of [Arora and Barak][AroraBarak07], Chapter 20,
Exercise 11 (which asks for polynomial-time recovery of a coprime pair with numerator and
denominator at most `N` from a bit prefix). -/
theorem eq_of_coprime_of_abs_div_sub_lt {j₁ r₁ j₂ r₂ N : ℕ} (hr₁0 : 0 < r₁) (hr₁ : r₁ ≤ N)
    (hr₂0 : 0 < r₂) (hr₂ : r₂ ≤ N) (hcop₁ : Nat.Coprime j₁ r₁) (hcop₂ : Nat.Coprime j₂ r₂)
    (hdist : |(j₁ : ℝ) / r₁ - (j₂ : ℝ) / r₂| < 1 / (N : ℝ) ^ 2) : j₁ = j₂ ∧ r₁ = r₂ := by
  have hden₁ : ((j₁ : ℚ) / r₁).den = r₁ := Int.ofNat.inj <| by
    simpa using den_div_eq_of_coprime (a := j₁) (b := r₁) (Int.natCast_pos.mpr hr₁0) hcop₁
  have hden₂ : ((j₂ : ℚ) / r₂).den = r₂ := Int.ofNat.inj <| by
    simpa using den_div_eq_of_coprime (a := j₂) (b := r₂) (Int.natCast_pos.mpr hr₂0) hcop₂
  have hq : (j₁ : ℚ) / r₁ = (j₂ : ℚ) / r₂ := by
    by_contra hne
    have := one_div_sq_le_abs_sub_of_den_le (hden₁.trans_le hr₁) (hden₂.trans_le hr₂) hne
    cast_linarith
  have hinj := div_int_inj (a := j₁) (b := r₁) (c := j₂) (d := r₂)
    (Int.natCast_pos.mpr hr₁0) (Int.natCast_pos.mpr hr₂0) hcop₁ hcop₂ (by simpa using hq)
  exact ⟨Int.ofNat.inj hinj.1, Int.ofNat.inj hinj.2⟩

/-- **Uniqueness of coprime fraction recovery from an approximation within `1 / (2 N ^ 2)`**
([Arora and Barak][AroraBarak07], Chapter 20, Exercises 7 and 11): if `(j₁, r₁)` and `(j₂, r₂)` are
coprime pairs of natural numbers with `0 < r₁ ≤ N` and `0 < r₂ ≤ N` whose quotients both lie within
`1 / (2 N ^ 2)` of `α : ℝ` (one strictly), then `j₁ = j₂` and `r₁ = r₂`. -/
theorem eq_of_coprime_of_abs_sub_div_lt {α : ℝ} {j₁ r₁ j₂ r₂ N : ℕ} (hr₁0 : 0 < r₁)
    (hr₁ : r₁ ≤ N) (hr₂0 : 0 < r₂) (hr₂ : r₂ ≤ N) (hcop₁ : Nat.Coprime j₁ r₁)
    (hcop₂ : Nat.Coprime j₂ r₂) (hα₁ : |α - (j₁ : ℝ) / r₁| < 1 / (2 * (N : ℝ) ^ 2))
    (hα₂ : |α - (j₂ : ℝ) / r₂| ≤ 1 / (2 * (N : ℝ) ^ 2)) : j₁ = j₂ ∧ r₁ = r₂ := by
  refine eq_of_coprime_of_abs_div_sub_lt hr₁0 hr₁ hr₂0 hr₂ hcop₁ hcop₂ ?_
  have htri := abs_sub_comm α ((j₁ : ℝ) / r₁) ▸ abs_sub_le ((j₁ : ℝ) / r₁) α ((j₂ : ℝ) / r₂)
  have hsum : 1 / (2 * (N : ℝ) ^ 2) + 1 / (2 * (N : ℝ) ^ 2) = 1 / (N : ℝ) ^ 2 := by ring
  linarith

end Rat
