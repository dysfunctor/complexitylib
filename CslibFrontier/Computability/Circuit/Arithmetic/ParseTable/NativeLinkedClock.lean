/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordClock
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLinkedRecordPath

/-!
# The linked coefficient evaluator at the border's clock and word width

The public program samples the whole matching and its record arrays. One reservation
exponent suffices both for all its instructions and for every workspace address, processor
count, stride and degree-bounded exponent in the packed input. The estimate leaves room
for any fixed polynomial auxiliary cost in the border parameters.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 16 and 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier
open Cslib.WordRAM Filter Real

/-- The actual border word width can address a fourth power of the input reservation volume. -/
theorem fourth_power_le_border_words {X : ℕ} (hX : 2 ≤ X) :
    X ^ 4 ≤ 2 ^ ⌈20 * logb 2 (X : ℝ)⌉₊ := by
  have hlog : 0 ≤ logb 2 (X : ℝ) :=
    logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ X by omega))
  let w := ⌈20 * logb 2 (X : ℝ)⌉₊
  change X ^ 4 ≤ 2 ^ w
  have hreal : (X : ℝ) ^ 4 ≤ (2 : ℝ) ^ w := calc
    _ = (2 : ℝ) ^ (logb 2 (X : ℝ) * (4 : ℝ)) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_logb (by norm_num) (by norm_num)
        (by exact_mod_cast (show 0 < X by omega))]
      norm_num
    _ ≤ (2 : ℝ) ^ (w : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have := Nat.le_ceil (20 * logb 2 (X : ℝ))
      change _ ≤ (⌈20 * logb 2 (X : ℝ)⌉₊ : ℝ)
      linarith)
    _ = _ := Real.rpow_natCast _ _
  exact_mod_cast hreal

/-- At the prescribed word width the fourth power of the volume is a lower
bound on the address space. This suffices for the quadratic writer and directory layouts. -/
theorem border_word_estimates {n R : ℕ} (hX : 4096 ≤ n * R) :
    let W := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
    40 ≤ W ∧ W ≤ 20 * (n * R) ∧ (n * R) ^ 4 ≤ 2 ^ W ∧ Fits W (2048 * (n * R) ^ 2) := by
  rw [← Nat.cast_mul]
  intro W
  let X := n * R
  have hbits := fourth_power_le_border_words (show 2 ≤ X by omega)
  have hlog : logb 2 (X : ℝ) ≤ X := by
    apply (logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).2
    rw [rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := X)).le
  refine ⟨?_, Nat.ceil_le.mpr ?_, hbits, ?_⟩
  · exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
      ((show 2 ^ 40 ≤ (4096 : ℕ) ^ 4 by decide).trans ((Nat.pow_le_pow_left hX 4).trans hbits))
  · rw [Nat.cast_mul 20 (n * R), Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hlog (by norm_num)
  · have hx : 2048 < X ^ 2 :=
      (by decide : 2048 < 4096).trans_le (hX.trans (Nat.le_self_pow (by decide) X))
    exact (Nat.mul_lt_mul_of_pos_right hx (by positivity : 0 < X ^ 2)).trans_le
      (by rw [← pow_add]; exact hbits)

/-- Rounding down the shorter clock stays within the input reservation volume. -/
theorem short_clock_le {n R : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 ≤ b) :
    ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊ ≤ n * R := by
  apply Nat.floor_le_of_le
  rw [Nat.cast_mul, mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hn) (sub_le_self 1 hb)) (by positivity)

/-- The square of the input reservation volume is an integer upper bound even
after rounding the larger clock up. -/
theorem large_clock_le_sq {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R) {b : ℝ} (hb : b ≤ 1) :
    ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ ≤ (n * R) ^ 2 := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, Nat.cast_mul, mul_comm (n : ℝ), mul_pow]
  refine mul_le_mul (le_self_pow₀ (Nat.one_le_cast.mpr hR) (by decide)) ?_
    (by positivity) (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num; linarith)

/-- At the manuscript's actual word width, every address through the larger clock fits. -/
theorem fits_border_clock {n R : ℕ} (hn : 2 ≤ n) (hR : 0 < R) {b : ℝ} (hb : b ≤ 1) :
    Fits ⌈20 * logb 2 ((n : ℝ) * R)⌉₊ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ := by
  have hX := hn.trans (Nat.le_mul_of_pos_right n hR)
  rw [← Nat.cast_mul]
  exact (large_clock_le_sq (by omega : 1 ≤ n) hR hb).trans_lt
    ((Nat.pow_lt_pow_right hX (by decide : 2 < 4)).trans_le (fourth_power_le_border_words hX))

/-- The larger-clock work also dominates the physical layout and the maximum reading,
guessing, and tally sizes, up to a linear overhead in the input length and circuit size. -/
theorem resource_le_pathTicks (w s n p : ℕ) :
    let k := 2 * n - 1
    space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2 ≤
      pathTicks w s n k p + (20 * n + s + 12) := by
  dsimp only
  rw [space_eq, pathTicks, ticks_eq]
  have hk : 2 * n - 1 ≤ 2 * n := by omega
  have hp : (7 * (2 * n - 1) + n) * p + p * (2 * n - 1) + p ≤
      (104 * (2 * n - 1) + 22 * n + 60) * p := by
    rw [Nat.mul_comm p (2 * n - 1)]
    nlinarith
  omega

/-- One reservation exponent simultaneously covers the native clock, the packed verifier's
whole memory, the processor and exponent counts, and the six-word stride at the prescribed
hardware width. Additional polynomial auxiliary work still fits. -/
theorem exists_large_clock_with_width {b : ℝ} (hb : 0 < b) (processors : ℕ → ℕ)
    (hp : PolynomiallyBounded processors) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < b ∧
      ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ aux : ℕ → ℕ, PolynomiallyBounded aux →
        ∀ᶠ n : ℕ in atTop,
          let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
          let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
          let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
          let k := 2 * n - 1
          ∀ p ≤ R * processors w,
            pathTicks w s n k p + aux (s + n + w) ≤ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ ∧
            Fits w (space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2) := by
  let b' := min b 1
  obtain ⟨ρ, hpos, hr, H⟩ :=
    exists_large_clock (show 0 < b' from lt_min hb zero_lt_one) processors hp
  refine ⟨ρ, hpos, hr.trans_le (min_le_left _ _), fun σ hs hσ aux haux => ?_⟩
  let total (M : ℕ) := aux M + (21 * M + 12)
  have htotal : PolynomiallyBounded total := by dsimp [total]; fun_prop
  filter_upwards [H σ hs hσ total htotal, eventually_ge_atTop 2] with n H hn
  let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
  let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
  let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
  let k := 2 * n - 1
  change ∀ p ≤ R * processors w, _ ∧ _
  intro p hproc
  have htime := H p hproc
  change pathTicks w s n k p + total (s + n + w) ≤ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b')⌉₊ at htime
  have hword := fits_border_clock (R := R) hn
    (show 0 < R by dsimp [R]; positivity) (min_le_right b 1)
  have hcmp : ⌈(R : ℝ) * (n : ℝ) ^ (1 + b')⌉₊ ≤ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ := by
    gcongr
    · exact_mod_cast (show 1 ≤ n by omega)
    · exact min_le_left _ _
  have hres := resource_le_pathTicks w s n p
  change space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2 ≤ pathTicks w s n k p + _ at hres
  change Fits w ⌈(R : ℝ) * (n : ℝ) ^ (1 + b')⌉₊ at hword
  change pathTicks w s n k p + aux (s + n + w) ≤ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ ∧
    Fits w (space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2)
  dsimp only [total] at htime
  exact ⟨le_trans (by omega) (htime.trans hcmp), hword.of_le (by omega)⟩

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.GuessFrame
open NativeVerifier Filter Real

/-- Each endpoint record, including a repeated site, fits the doubled-processor budget
when at most one record is used per slot. -/
theorem pathTicks_le_double_of_links_le {p n links : ℕ} (count : links ≤ p * n) (w s k : ℕ) :
    pathTicks w s n k p links ≤ NativeVerifier.pathTicks w s n k (2 * p) + 2 := by
  have hl := Nat.mul_le_mul_left 20 count
  unfold pathTicks LinkerWords.ticks NativeVerifier.pathTicks PackedWords.ticks
  rw [ticks_eq, ticks_eq]
  linarith only [hl, Nat.zero_le ((7 * w + 9) * (p * k * 6)), Nat.zero_le (104 * k * p),
    Nat.zero_le (2 * n * p), Nat.zero_le (60 * p)]

/-- The clock and word width depend only on the number of endpoint records. -/
theorem exists_large_clock_of_links_le {b : ℝ} (hb : 0 < b) (processors : ℕ → ℕ)
    (hp : PolynomiallyBounded processors) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < b ∧
      ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ aux : ℕ → ℕ, PolynomiallyBounded aux →
        ∀ᶠ n : ℕ in atTop,
          let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
          let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
          let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
          let k := 2 * n - 1
          ∀ p ≤ R * processors w, ∀ links ≤ p * n,
            pathTicks w s n k p links + aux (s + n + w) ≤ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ ∧
            Fits w (space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2) := by
  obtain ⟨ρ, pos, small, H⟩ :=
    exists_large_clock_with_width hb (fun x => 2 * processors x) (by fun_prop)
  refine ⟨ρ, pos, small, fun σ hs hσ aux haux => ?_⟩
  filter_upwards [H σ hs hσ (fun M => aux M + 2) (by fun_prop)] with n ht
  intro R w s k p hproc links count
  have twice : 2 * p ≤ R * (2 * processors w) := by
    rw [Nat.mul_left_comm R]
    exact Nat.mul_le_mul_left 2 hproc
  obtain ⟨hc, hw⟩ := ht (2 * p) twice
  refine ⟨?_, hw.of_le ?_⟩
  · apply le_trans _ hc
    rw [Nat.add_comm _ 2, ← Nat.add_assoc]
    exact Nat.add_le_add_right (pathTicks_le_double_of_links_le count w s k) _
  · simp only [space_eq]
    gcongr <;> omega

/-- The executable coefficient program, including the binary choices at all paired slots,
fits the manuscript's larger clock and word width simultaneously. The result applies to
every well-formed matching up to the processor bound. -/
theorem exists_linked_large_clock {b : ℝ} (hb : 0 < b) (processors : ℕ → ℕ)
    (hp : PolynomiallyBounded processors) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < b ∧
      ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ aux : ℕ → ℕ, PolynomiallyBounded aux →
        ∀ᶠ n : ℕ in atTop,
          let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
          let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
          let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
          let k := 2 * n - 1
          ∀ p ≤ R * processors w, ∀ {links : ℕ}, LinkerWords.Diagram p n links →
            pathTicks w s n k p links + aux (s + n + w) ≤ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ ∧
            Fits w (space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2) := by
  obtain ⟨ρ, pos, small, H⟩ := exists_large_clock_of_links_le hb processors hp
  refine ⟨ρ, pos, small, fun σ hs hσ aux haux => ?_⟩
  filter_upwards [H σ hs hσ aux haux] with n clock
  intro R w s k p hproc links D
  exact clock p hproc links ((Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans (links_le D))

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
