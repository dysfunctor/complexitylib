/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalJobRoom
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AugmentedGraphReservation
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawColumn
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CharTwoColumnResources
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalAdmissionBounds
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalWindowBounds
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalCartierBounds

/-! # Polynomial padding and exponent margins for the prime-characteristic verifier -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

/-- Size of the header shared by every literal window. -/
@[expose] def diagonalPrefixBudget (rV wc : ℕ) : ℕ :=
  2 * wc + 2 * wc + 12 * (wc + 1) + 18 + (rV + 2) * (4 * (wc + 1) + 2)

/-- Reserve a quarter of the static store for the layout tables. The remaining
words cover the header and both sets of entry pins, uniformly in the chosen depth. -/
theorem exists_diagonal_padding (rV card degree stages : ℕ)
    {budget : ℕ → ℕ} (hb : PolynomiallyBounded budget) :
    ∃ pad : ℕ → ℕ, PolynomiallyBounded pad ∧ ∀ M,
      4 * ((degree + 20) * (M + 1) ^ 2) ≤ pad M / 4 ∧
      ∀ depth wc, depth ≤ M + 1 → wc ≤ M →
        95 + rV + 2 * (depth * stages) + card + (2 * card * card + card) +
          4 * (wc + 1) + diagonalPrefixBudget rV wc + 6 * budget M + pad M / 4 ≤ pad M := by
  let header (depth wc M : ℕ) := 95 + rV + 2 * (depth * stages) + card +
    (2 * card * card + card) + 4 * (wc + 1) + diagonalPrefixBudget rV wc + 6 * budget M
  let pad (M : ℕ) := 4 * (header (M + 1) M M + 4 * ((degree + 20) * (M + 1) ^ 2))
  refine ⟨pad, ?_, fun M => ⟨?_, ?_⟩⟩
  · unfold pad header diagonalPrefixBudget
    fun_prop
  · unfold pad
    omega
  · intro depth wc hd hw
    have h : header depth wc M ≤ header (M + 1) M M := by
      unfold header diagonalPrefixBudget
      gcongr
    change header depth wc M + pad M / 4 ≤ pad M
    unfold pad
    omega

/-- One choice of short-clock exponent pays for both rounding losses. -/
theorem diagonal_exponent_margins {ε b : ℝ} {d : ℕ} (hε : 0 < ε) (hd : 0 < d)
    (hb : b ≤ ε / (4 * (d : ℝ) + 200)) :
    2 * b + 10 * (b / 20) < ε / (d : ℝ) ∧ 2 * b + 10 * (b / 20) < 7 * ε / 400 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : 2 * b + 10 * (b / 20) ≤ (5 / 2 * ε) / (4 * (d : ℝ) + 200) := by
    rw [mul_div_assoc]
    linarith only [hb]
  constructor
  · apply h.trans_lt
    rw [div_lt_div_iff₀ (by positivity) hd']
    nlinarith only [hε, hd']
  · apply h.trans_lt
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hε, hd']

/-- Any binary exponent whose power fits in the input rectangle fits the word width. -/
theorem diagonal_exponent_le_word {x wc i : ℕ} (hw : x ^ 4 ≤ 2 ^ wc)
    (hi : 2 ^ i ≤ x) : i ≤ wc :=
  (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    (hi.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) x).trans hw))

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
