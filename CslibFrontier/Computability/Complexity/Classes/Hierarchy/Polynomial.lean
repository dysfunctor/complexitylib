/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.TimePolylog
import CslibFrontier.Computability.Complexity.Classes.Constructible.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Rat.Approximation
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Deterministic time hierarchy at distinct polynomial degrees

For real exponents `1 ≤ a < b`, native multitape deterministic time on bit strings grows strictly
from the floor of `n ^ a` to the floor of `n ^ b`. A rational degree between `a` and `b`
supplies a time-constructible lower clock by integer exponentiation and root extraction. The
existing polylogarithmic-gap hierarchy then separates that clock from the upper degree.
The integer results follow by rewriting the floors.

## Main results

* `Cslib.Complexity.DTIME_rpow_ssubset_DTIME_rpow`: separation at real polynomial degrees.
* `Cslib.Complexity.DTIME_pow_ssubset_DTIME_pow`: separation at integer polynomial degrees.
-/

namespace Cslib.Complexity

open Turing.MultiTapeTM Filter
open scoped Nat Topology

private theorem timeConstructible_nthRoot_succ_pow {p q : ℕ} (hq : 0 < q) (hqp : q ≤ p) :
    TimeConstructible (fun n => Nat.nthRoot q ((n + 1) ^ p)) :=
  timeConstructible_succ.comp_of_computableInPolyTime
    (ComputableInPolyTime.binary_nthRoot' (.const q) (ComputableInPolyTime.binary_pow' .id'
      (.const p))) fun n =>
    (Nat.le_nthRoot_iff hq.ne').mpr (Nat.pow_le_pow_right n.succ_pos hqp)

private theorem polynomialClock_log_bound {p q : ℕ} (hq : 0 < q) (n : ℕ) :
    Nat.log 2 (Nat.nthRoot q ((n + 1) ^ p) + 1) + 1 ≤
      (p + 2) * (Nat.log 2 (n + 1) + 1) := by
  let m := (n + 1) ^ p
  have hm : 0 < m := Nat.pow_pos n.succ_pos
  have hroot : Nat.nthRoot q m ≤ m :=
    (Nat.le_self_pow hq.ne' _).trans (Nat.pow_nthRoot_le (.inl hq.ne'))
  have hlog := Nat.log_mono_right (b := 2) (show Nat.nthRoot q m + 1 ≤ m * 2 by omega)
  rw [Nat.log_mul_base Nat.one_lt_two hm.ne'] at hlog
  have hsize : m.size ≤ p * (n + 1).size + 1 := Nat.size_pow_le (n + 1) p
  rw [Nat.size_eq_log_two_add_one hm.ne', Nat.size_eq_log_two_add_one n.succ_ne_zero] at hsize
  change Nat.log 2 m + 1 ≤ p * (Nat.log 2 (n + 1) + 1) + 1 at hsize
  change Nat.log 2 (Nat.nthRoot q m + 1) + 1 ≤ _
  rw [Nat.add_mul, Nat.two_mul]
  omega

private theorem eventually_polylog_nthRoot_le_floor_rpow {p q : ℕ} (hq : 0 < q) {b : ℝ}
    (hb : (p : ℝ) / q < b) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.nthRoot q ((n + 1) ^ p) + 1) *
        (Nat.log 2 (Nat.nthRoot q ((n + 1) ^ p) + 1) + 1) ^ k ≤
      ⌊((n + 1 : ℕ) : ℝ) ^ b⌋₊ := by
  let r : ℝ := (p : ℝ) / q
  filter_upwards [Nat.eventually_mul_log_add_pow_le_rpow Nat.one_lt_two 1 1 k
    (K := 2 * ((p : ℝ) + 2) ^ k) (by positivity) (sub_pos.mpr hb)] with n hlog
  let m := Nat.nthRoot q ((n + 1) ^ p)
  let x : ℝ := (n + 1 : ℕ)
  let L : ℝ := (Nat.log 2 (n + 1) : ℝ) + 1
  have hx : 0 < x := by positivity
  have hx1 : 1 ≤ x := by
    change (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)
    exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hm : (m : ℝ) + 1 ≤ 2 * x ^ r := by
    have h₁ : (m : ℝ) ≤ x ^ r := by
      dsimp only [m, x, r]
      rw [← Nat.floor_rpow_div_natCast_eq_nthRoot_pow p q (n + 1) hq.ne']
      exact Nat.floor_le (Real.rpow_nonneg hx.le _)
    linarith [Real.one_le_rpow hx1 (show 0 ≤ r by positivity)]
  have hl : (Nat.log 2 (m + 1) : ℝ) + 1 ≤ ((p : ℝ) + 2) * L := by
    dsimp only [L, m]
    exact_mod_cast polynomialClock_log_bound (p := p) hq n
  apply (Nat.le_floor_iff (Real.rpow_nonneg hx.le _)).mpr
  push_cast
  change ((m : ℝ) + 1) * ((Nat.log 2 (m + 1) : ℝ) + 1) ^ k ≤ x ^ b
  have hnx : (n : ℝ) ≤ x := by
    change (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)
    exact_mod_cast n.le_succ
  have hlog' : 2 * ((p : ℝ) + 2) ^ k * L ^ k ≤ x ^ (b - r) :=
    (by simpa only [Nat.cast_one] using hlog : _ ≤ (n : ℝ) ^ (b - r)).trans
      (Real.rpow_le_rpow (by positivity) hnx (sub_nonneg.mpr hb.le))
  real_log [hm, hl, hlog']

/-- Distinct real polynomial exponents starting at one yield distinct time classes.
This version uses the floor of `(n + 1) ^ a` as its clock. -/
private theorem DTIME_succ_rpow_ssubset_DTIME_succ_rpow {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    DTIME encBits (fun n => ⌊((n + 1 : ℕ) : ℝ) ^ a⌋₊) ⊂
      DTIME encBits (fun n => ⌊((n + 1 : ℕ) : ℝ) ^ b⌋₊) := by
  obtain ⟨p, q, hq, har, hrb⟩ :=
    exists_nat_div_nat_btwn ((zero_le_one.trans ha).trans_lt hab) hab
  have hpq : q ≤ p := by
    exact_mod_cast (one_le_div (Nat.cast_pos.mpr hq)).mp (ha.trans har.le)
  obtain ⟨k, hk⟩ := exists_DTIME_ssubset_DTIME_polylog
  refine ssubset_of_subset_of_ssubset (DTIME_mono fun n => ?_)
    (hk (timeConstructible_nthRoot_succ_pow hq hpq)
      (fun n => n.le_succ.trans
        ((Nat.le_nthRoot_iff hq.ne').mpr (Nat.pow_le_pow_right n.succ_pos hpq)))
      (eventually_polylog_nthRoot_le_floor_rpow hq hrb k))
  rw [← Nat.floor_rpow_div_natCast_eq_nthRoot_pow p q (n + 1) hq.ne']
  exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n.succ_pos) har.le)

private theorem DTIME_succ_rpow_eq_DTIME_rpow (a : ℝ) (ha : 0 ≤ a) :
    DTIME encBits (fun n => ⌊((n + 1 : ℕ) : ℝ) ^ a⌋₊) =
      DTIME encBits (fun n => ⌊(n : ℝ) ^ a⌋₊) := by
  apply Set.Subset.antisymm
  · let C := ⌈(2 : ℝ) ^ a⌉₊
    have hC : (2 : ℝ) ^ a ≤ C := Nat.le_ceil _
    have hC₁ : 1 ≤ C := by
      exact_mod_cast (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) ha).trans hC
    apply DTIME_mono_of_le_mul_add (C := C)
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [Nat.zero_add, Nat.cast_one, Real.one_rpow, Nat.floor_one] using
        hC₁.trans (Nat.le_add_left _ _)
    · apply Nat.floor_le_of_le
      push_cast
      have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast (show n + 1 ≤ 2 * n by omega)
      rw [← mul_add_one]
      real_log [h2n, hC, Nat.lt_floor_add_one ((n : ℝ) ^ a)]
  · exact DTIME_mono fun n =>
      Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast n.le_succ) ha)

/-- On bit strings, native deterministic time grows strictly from the floor of `n ^ a` to
the floor of `n ^ b` for real exponents `1 ≤ a < b`. -/
public theorem DTIME_rpow_ssubset_DTIME_rpow {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    DTIME encBits (fun n => ⌊(n : ℝ) ^ a⌋₊) ⊂ DTIME encBits (fun n => ⌊(n : ℝ) ^ b⌋₊) := by
  rw [← DTIME_succ_rpow_eq_DTIME_rpow a (zero_le_one.trans ha),
    ← DTIME_succ_rpow_eq_DTIME_rpow b (zero_le_one.trans (ha.trans hab.le))]
  exact DTIME_succ_rpow_ssubset_DTIME_succ_rpow ha hab

/-- Distinct positive integer polynomial degrees with shifted input lengths give distinct
deterministic time classes. -/
public theorem DTIME_succ_pow_ssubset_DTIME_succ_pow {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    DTIME encBits (fun n => (n + 1) ^ a) ⊂ DTIME encBits (fun n => (n + 1) ^ b) := by
  simpa only [Real.rpow_natCast, ← Nat.cast_pow, Nat.floor_natCast] using
    DTIME_succ_rpow_ssubset_DTIME_succ_rpow (a := a) (b := b)
      (by exact_mod_cast ha) (by exact_mod_cast hab)

/-- Distinct positive integer polynomial degrees give distinct deterministic time classes. -/
public theorem DTIME_pow_ssubset_DTIME_pow {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    DTIME encBits (fun n => n ^ a) ⊂ DTIME encBits (fun n => n ^ b) := by
  simpa only [DTIME_succ_pow_eq] using DTIME_succ_pow_ssubset_DTIME_succ_pow ha hab

end Cslib.Complexity
