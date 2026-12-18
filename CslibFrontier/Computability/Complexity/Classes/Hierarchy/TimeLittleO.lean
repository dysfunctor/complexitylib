/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Constructible
public import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.TimeCutoff
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Nat.AffineBound
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Size

/-!
# The time hierarchy theorem with the textbook gap

[Arora and Barak, Theorem 3.1][AroraBarak09]: if `f` and `g` are time-constructible and
`f n * log (f n) = o(g n)`, then `DTIME f ⊂ DTIME g`. The diagonal of `Hierarchy.TimeCutoff`
simulates only machines with descriptions of fewer than `ℓ n` bits, and the universal machine's
overhead is a polynomial in `ℓ n`. Taking `ℓ n` to be the number `u n` of binary digits that `g n`
has in excess of those of `F n = f n * (Nat.size (f n) + 1)` makes the overhead of the universal
machine a polynomial in `u`; as `g n ≥ 2 ^ (u n - 1) * F n`, a polynomial in `u n` is eventually
below the ratio `g n / F n`. The clock is `(f n + 1) * (u n + 1)`, which eventually exceeds every
`c * f n + c`. The cutoff and the clock are computed within time `O(g n)` from `f n` and `g n` in
binary, by polynomial-time binary arithmetic, so the clock need not be time-constructible within
`O(f n * u n)`.

## Main results

* `Cslib.Complexity.DTIME_ssubset_DTIME_of_isLittleO`: the time hierarchy theorem for
  time-constructible bounds with `f n * log (f n) = o(g n)`. The hypothesis `n ≤ f n` is part of
  Arora and Barak's definition of time constructibility and is omitted from this library's
  `Cslib.Complexity.TimeConstructible`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Theorem 3.1][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Filter Asymptotics

namespace LittleO

/-- The cutoff on the length of descriptions: the number of binary digits of `g n` in excess of
those of `f n * (Nat.size (f n) + 1)`. -/
private def cutoff (f g : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.size (g n) - Nat.size (f n * (Nat.size (f n) + 1))

/-- The clock of the diagonal: `f n + 1` times one plus the cutoff. -/
private def clock (f g : ℕ → ℕ) (n : ℕ) : ℕ := (f n + 1) * (cutoff f g n + 1)

/-! ### Computing the cutoff and the clock -/

/-- The cutoff and the clock are computed in binary within time and space `O(g n)`, from `f n`
and `g n` in binary by polynomial-time arithmetic. -/
private theorem computableInO_cutoff_clock {f g : ℕ → ℕ} (hf : TimeConstructible f)
    (hg : TimeConstructible g) (hfg : ∀ᶠ n in atTop, f n ≤ g n) :
    ComputableInOWithOutput (fun x : List Bool => cutoff f g x.length) encBits encNat
      (fun x => g x.length) (fun x => g x.length) ∧
    ComputableInOWithOutput (fun x : List Bool => clock f g x.length) encBits encNat
      (fun x => g x.length) (fun x => g x.length) := by
  have hpair := hf.computableInO.prod hg.computableInO
  have hsize : ComputableInPolyTime Nat.size encNat encNat :=
    ComputableInPolyTime.unary_to_binary.comp ComputableInPolyTime.binary_size
  have hu : ComputableInPolyTime
      (fun p : ℕ × ℕ => Nat.size p.2 - Nat.size (p.1 * (Nat.size p.1 + 1)))
      (encProd encNat encNat) encNat := by fun_prop
  have hJ : ComputableInPolyTime
      (fun p : ℕ × ℕ => (p.1 + 1) *
        (Nat.size p.2 - Nat.size (p.1 * (Nat.size p.1 + 1)) + 1))
      (encProd encNat encNat) encNat := by fun_prop
  obtain ⟨C, hC⟩ := Nat.exists_le_mul_add_of_eventually_le
    (f := fun n => f n + g n) (g := fun n => 2 * g n) (by
      filter_upwards [hfg] with n h
      omega)
  refine ⟨((ComputableInPolyTime.natPair_inO hu).comp hpair).mono (4 * C + 2) (fun x => ?_)
    fun x => ?_, ((ComputableInPolyTime.natPair_inO hJ).comp hpair).mono (4 * C + 2)
    (fun x => ?_) fun x => ?_⟩
  all_goals
    have h₁ := hC x.length
    have e : C * (2 * g x.length) = 2 * (C * g x.length) := by ring
    have e' : (4 * C + 2) * (g x.length + 1) = 4 * (C * g x.length) + 4 * C + 2 * g x.length + 2 :=
      by ring
    omega

/-! ### The asymptotics -/

/-- `f n * (Nat.size (f n) + 1)` is below any constant fraction of `g n`, eventually, when
`f n * log (f n) = o(g n)`: the number of binary digits of `m ≥ 3` is at most `4 * log m`. -/
private theorem eventually_mul_size_le {f g : ℕ → ℕ} (hn : ∀ n, n ≤ f n)
    (hfg : (fun n => (f n : ℝ) * Real.log (f n)) =o[atTop] fun n => (g n : ℝ)) (M : ℕ) :
    ∀ᶠ n in atTop, M * (f n * (Nat.size (f n) + 1)) ≤ g n := by
  have h := hfg.def (show (0 : ℝ) < 1 / (4 * M + 1) by positivity)
  filter_upwards [h, eventually_ge_atTop 3] with n hn' hn3
  have hf3 : 3 ≤ f n := hn3.trans (hn n)
  have hfpos : (0 : ℝ) < f n := by exact_mod_cast (by omega : 0 < f n)
  have hlog1 : 1 ≤ Real.log (f n) := by
    rw [Real.le_log_iff_exp_le hfpos]
    cast_linarith [hf3, Real.exp_one_lt_d9]
  have hs1 : 1 ≤ Nat.size (f n) := Nat.size_pos.mpr (by omega)
  have hpow : 2 ^ (Nat.size (f n) - 1) ≤ f n := Nat.lt_size.mp (by omega)
  have hlogpow : ((Nat.size (f n) - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (f n) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  have hsz : (Nat.size (f n) : ℝ) + 1 ≤ 4 * Real.log (f n) := by
    have h₂ : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h₃ : ((Nat.size (f n) - 1 : ℕ) : ℝ) = Nat.size (f n) - 1 := by
      rw [Nat.cast_sub hs1]; simp
    have h₄ : (0 : ℝ) ≤ Nat.size (f n) - 1 := by rw [← h₃]; positivity
    nlinarith
  have hfl : (0 : ℝ) ≤ f n * Real.log (f n) := by positivity
  rw [Real.norm_of_nonneg hfl, Real.norm_of_nonneg (by positivity)] at hn'
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have key : (M : ℝ) * (f n * (Nat.size (f n) + 1)) ≤ g n := by
    calc (M : ℝ) * (f n * (Nat.size (f n) + 1)) ≤ M * (f n * (4 * Real.log (f n))) := by
          gcongr
      _ = 4 * M * (f n * Real.log (f n)) := by ring
      _ ≤ 4 * M * (1 / (4 * M + 1) * g n) := by gcongr
      _ = (4 * M / (4 * M + 1)) * g n := by ring
      _ ≤ 1 * g n := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = g n := one_mul _
  exact_mod_cast key

/-- The cutoff tends to infinity. -/
private theorem eventually_le_cutoff {f g : ℕ → ℕ} (hn : ∀ n, n ≤ f n)
    (h : ∀ M : ℕ, ∀ᶠ n in atTop, M * (f n * (Nat.size (f n) + 1)) ≤ g n) (c : ℕ) :
    ∀ᶠ n in atTop, c ≤ cutoff f g n := by
  filter_upwards [h (2 ^ c), eventually_ge_atTop 1] with n hM hn1
  have hF : f n * (Nat.size (f n) + 1) ≠ 0 :=
    Nat.mul_ne_zero (by have := hn n; omega) (Nat.succ_ne_zero _)
  have hsize := Nat.size_le_size hM
  rw [mul_comm, ← Nat.shiftLeft_eq, Nat.size_shiftLeft hF] at hsize
  unfold cutoff
  omega

/-- A power of two to the cutoff times `f n * (Nat.size (f n) + 1)` is at most `2 * g n`. -/
private theorem eventually_two_pow_cutoff_le {f g : ℕ → ℕ} (hn : ∀ n, n ≤ f n)
    (h : ∀ M : ℕ, ∀ᶠ n in atTop, M * (f n * (Nat.size (f n) + 1)) ≤ g n) :
    ∀ᶠ n in atTop, 2 ^ cutoff f g n * (f n * (Nat.size (f n) + 1)) ≤ 2 * g n := by
  filter_upwards [h 1, eventually_ge_atTop 1] with n h1 hn1
  have hF1 : 1 ≤ f n * (Nat.size (f n) + 1) :=
    Nat.mul_pos (by have := hn n; omega) (Nat.succ_pos _)
  rw [one_mul] at h1
  have hsize := Nat.size_le_size h1
  have hg1 : 1 ≤ Nat.size (g n) := Nat.size_pos.mpr (by omega)
  have h2 : 2 ^ (Nat.size (g n) - 1) ≤ g n := Nat.lt_size.mp (by omega)
  have h3 := Nat.lt_size_self (f n * (Nat.size (f n) + 1))
  unfold cutoff
  calc 2 ^ (Nat.size (g n) - Nat.size (f n * (Nat.size (f n) + 1))) *
        (f n * (Nat.size (f n) + 1))
      ≤ 2 ^ (Nat.size (g n) - Nat.size (f n * (Nat.size (f n) + 1))) *
        2 ^ Nat.size (f n * (Nat.size (f n) + 1)) := Nat.mul_le_mul_left _ h3.le
    _ = 2 * 2 ^ (Nat.size (g n) - 1) := by
        rw [← pow_add, ← pow_succ']
        congr 1
        omega
    _ ≤ 2 * g n := Nat.mul_le_mul_left _ h2

/-- The cost of the diagonal below the cutoff is eventually below `g n`, for any exponent `k`. -/
private theorem eventually_cost_le {f g : ℕ → ℕ} (hn : ∀ n, n ≤ f n)
    (h : ∀ M : ℕ, ∀ᶠ n in atTop, M * (f n * (Nat.size (f n) + 1)) ≤ g n) (k : ℕ) :
    ∀ᶠ n in atTop, n + (cutoff f g n + 1) ^ k *
      ((clock f g n + 1) * (Nat.log 2 (clock f g n + 1) + 1)) ≤ g n := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((PolynomiallyBounded.eventually_lt_two_pow
      (f := fun u => 2 + 4 * (u + 3) ^ (k + 2)) (by fun_prop)).mono fun _ => le_of_lt)
  filter_upwards [eventually_le_cutoff hn h U, eventually_two_pow_cutoff_le hn h,
    eventually_ge_atTop 1] with n hu h2 hn1
  have ha1 : 1 ≤ f n := hn1.trans (hn n)
  have hPoly : 2 + 4 * (cutoff f g n + 3) ^ (k + 2) ≤ 2 ^ cutoff f g n := hU _ hu
  set a := f n with ha
  set u := cutoff f g n with hudef
  set S := Nat.size a + 1 with hS
  have hJ : clock f g n = (a + 1) * (u + 1) := rfl
  rw [hJ]
  have ha2 : a + 1 ≤ 2 ^ Nat.size a := Nat.lt_size_self a
  have hu2 : u + 2 ≤ 2 ^ (u + 1) := Nat.lt_two_pow_self (n := u + 1)
  have hJ1 : (a + 1) * (u + 1) + 1 ≤ (a + 1) * (u + 2) := by nlinarith
  have hJ2 : (a + 1) * (u + 1) + 1 < 2 ^ (Nat.size a + u + 2) := by
    calc (a + 1) * (u + 1) + 1 ≤ (a + 1) * (u + 2) := hJ1
      _ ≤ 2 ^ Nat.size a * 2 ^ (u + 1) := Nat.mul_le_mul ha2 hu2
      _ = 2 ^ (Nat.size a + u + 1) := by rw [← pow_add]; ring_nf
      _ < 2 ^ (Nat.size a + u + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlog : Nat.log 2 ((a + 1) * (u + 1) + 1) < Nat.size a + u + 2 :=
    Nat.log_lt_of_lt_pow (by omega) hJ2
  have hc1 : Nat.log 2 ((a + 1) * (u + 1) + 1) + 1 ≤ S * (u + 3) := by
    have : Nat.size a + u + 2 ≤ S * (u + 3) := by rw [hS]; nlinarith
    omega
  have hY : ((a + 1) * (u + 1) + 1) * (Nat.log 2 ((a + 1) * (u + 1) + 1) + 1) ≤
      2 * (a * S) * (u + 3) ^ 2 := by
    calc ((a + 1) * (u + 1) + 1) * (Nat.log 2 ((a + 1) * (u + 1) + 1) + 1)
        ≤ ((2 * a) * (u + 3)) * (S * (u + 3)) :=
          Nat.mul_le_mul (hJ1.trans (Nat.mul_le_mul (by omega) (by omega))) hc1
      _ = 2 * (a * S) * (u + 3) ^ 2 := by ring
  have haF : a ≤ a * S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hpow : (u + 1) ^ k ≤ (u + 3) ^ k := Nat.pow_le_pow_left (by omega) k
  have hbound : n + (u + 1) ^ k * (((a + 1) * (u + 1) + 1) *
      (Nat.log 2 ((a + 1) * (u + 1) + 1) + 1)) ≤ a * S * (1 + 2 * (u + 3) ^ (k + 2)) := by
    have h₁ := Nat.mul_le_mul hpow hY
    have h₂ : n ≤ a * S := (hn n).trans haF
    have e : (u + 3) ^ k * (2 * (a * S) * (u + 3) ^ 2) = 2 * (a * S) * (u + 3) ^ (k + 2) := by
      ring
    have e₂ : a * S * (1 + 2 * (u + 3) ^ (k + 2)) = a * S + 2 * (a * S) * (u + 3) ^ (k + 2) := by
      ring
    omega
  have hfin : 2 * (a * S * (1 + 2 * (u + 3) ^ (k + 2))) ≤ 2 * g n := by
    calc 2 * (a * S * (1 + 2 * (u + 3) ^ (k + 2)))
        = a * S * (2 + 4 * (u + 3) ^ (k + 2)) := by ring
      _ ≤ a * S * 2 ^ u := Nat.mul_le_mul_left _ hPoly
      _ = 2 ^ u * (a * S) := mul_comm _ _
      _ ≤ 2 * g n := h2
  omega

end LittleO

open LittleO in
/-- **The time hierarchy theorem.** If `f` and `g` are time-constructible, `n ≤ f n` and
`f n * log (f n) = o(g n)`, then `DTIME f` is strictly contained in `DTIME g`
[Arora and Barak, Theorem 3.1][AroraBarak09]. The hypothesis `n ≤ f n` is part of Arora and
Barak's definition of time constructibility, which this library's `TimeConstructible` omits; the
statement fails without it, for example for `f = g = 1`. The proof diagonalizes over descriptions
of fewer than `cutoff f g n` bits, so that the polynomial overhead of the universal machine is below
the factor `g n / (f n * log (f n))` (`Cslib.Complexity.exists_DTIME_ssubset_DTIME_of_cutoff`). -/
theorem DTIME_ssubset_DTIME_of_isLittleO {f g : ℕ → ℕ} (hf : TimeConstructible f)
    (hg : TimeConstructible g) (hn : ∀ n, n ≤ f n)
    (hfg : (fun n => (f n : ℝ) * Real.log (f n)) =o[atTop] fun n => (g n : ℝ)) :
    DTIME encBits f ⊂ DTIME encBits g := by
  have h := eventually_mul_size_le hn hfg
  have hfg' : ∀ᶠ n in atTop, f n ≤ g n := by
    filter_upwards [h 1] with n h1
    have : f n ≤ f n * (Nat.size (f n) + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  obtain ⟨hℓ, hJ⟩ := computableInO_cutoff_clock hf hg hfg'
  obtain ⟨k, hk⟩ := exists_DTIME_ssubset_DTIME_of_cutoff
  refine hk hℓ hJ (fun L => (eventually_le_cutoff hn h (L + 1)).mono fun n hn => hn)
    (fun c => ?_) (Eventually.of_forall fun n => le_rfl) (eventually_cost_le hn h k)
  filter_upwards [eventually_le_cutoff hn h c] with n hc
  change c * f n + c ≤ (f n + 1) * (cutoff f g n + 1)
  nlinarith

end Cslib.Complexity
