/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Time
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.TimeCutoff
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LogClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.NatLog

/-!
# The time hierarchy with a polylogarithmic gap

With the universal machine running a fixed machine for `t` steps within time `O(t log t)`
(`Turing.MultiTapeTM.Universal.computableInO_universal_nlogn`), the clocked diagonal on short
descriptions `Cslib.Complexity.timeDiagonal J` of `Hierarchy.Time` is computable within time and
space `O(n + (log (n + 1) + 1) ^ k * (J n + 1) * (log (J n + 1) + 1))` on inputs of length `n`,
for a time-constructible clock `J` and an absolute constant `k`
(`Cslib.Complexity.exists_computableInO_timeDiagonal_polylog`). On a short description, of
`L ≤ log n` bits, the decoded description has encoded length polynomial in `L`, so the overhead of
the universal machine, polynomial in that length, is polylogarithmic in `n`; the symbols are bits.
This is the diagonal below the cutoff `Nat.size` of `Hierarchy.TimeCutoff`, whose cost theorem it
specializes.

The diagonal argument of `Hierarchy.Time` then gives `DTIME f ⊂ DTIME g`
[Arora and Barak, Theorem 3.1][AroraBarak09], [Sipser, Theorem 9.10][Sipser2013]:

* when a time-constructible clock `J` eventually exceeds every `c * f n + c` and
  `n + (log (n + 1) + 1) ^ k * (J n + 1) * (log (J n + 1) + 1) ≤ g n` eventually
  (`Cslib.Complexity.exists_DTIME_ssubset_DTIME_of_clock_polylog`), or when the clock beats each
  `c * f n + c` only at arbitrarily large lengths and `f ≤ g` eventually
  (`Cslib.Complexity.exists_DTIME_ssubset_DTIME_of_frequently_clock_polylog`);
* when `f` is time-constructible, `n ≤ f n` and `(f n + 1) * (log (f n + 1) + 1) ^ k ≤ g n`
  eventually (`Cslib.Complexity.exists_DTIME_ssubset_DTIME_polylog`), with the clock
  `f n * (Nat.size (f n) + 1)` of `Hierarchy.LogClock`.

Each statement asserts an absolute exponent `k`, chosen before the bounds. The bounds are monotone
in `k`, so one exponent serves any finitely many of them. The gap is a polylogarithmic factor.
`Hierarchy.TimeLittleO` proves the textbook `f n * log (f n) = o(g n)` instead, by cutting the
length of the descriptions below a more slowly growing function than `log n`. Here the exponent `k`
comes from the polynomial overhead of the universal machine in the description and from the
degree of the description decoder; for time-constructible `f` it also absorbs the logarithmic
inflation of the clock `f n * (Nat.size (f n) + 1)` and the `J log J` term.

## Main results

* `Cslib.Complexity.exists_computableInO_timeDiagonal_polylog`: the clocked diagonal within time
  `O(n + polylog(n) * J log J)`.
* `Cslib.Complexity.exists_setOf_timeDiagonal_mem_DTIME_polylog`: its problem is in the
  corresponding class.
* `Cslib.Complexity.exists_DTIME_not_subset_DTIME_of_clock_polylog`,
  `Cslib.Complexity.exists_DTIME_ssubset_DTIME_of_frequently_clock_polylog`,
  `Cslib.Complexity.exists_DTIME_ssubset_DTIME_of_clock_polylog`: the time hierarchy for a clock.
* `Cslib.Complexity.exists_DTIME_ssubset_DTIME_polylog`: the time hierarchy for a
  time-constructible bound, with gap `f * polylog f`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Filter

/-- **The clocked diagonal in time `O(n + polylog(n) · J log J)`.** There is an absolute constant
`k` such that, for every time-constructible clock `J`, the clocked diagonal on short descriptions
is computable within time and space `O(n + (log (n + 1) + 1) ^ k * (J n + 1) * (log (J n + 1) + 1))`
on inputs of length `n`. It is the diagonal below the cutoff `Nat.size`
(`Cslib.Complexity.timeDiagonal_eq_cutDiagonal`) with the clock computed within time `O(n + J n)`,
so the bound is that of `Cslib.Complexity.exists_computableInO_cutDiagonal`, with
`Nat.size n + 1 ≤ 2 * (log (n + 1) + 1)`. -/
theorem exists_computableInO_timeDiagonal_polylog : ∃ k, ∀ {J : ℕ → ℕ}, TimeConstructible J →
    ComputableInOWithOutput (timeDiagonal J) encBits encBool
      (fun x => x.length + (Nat.log 2 (x.length + 1) + 1) ^ k *
        ((J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1)))
      fun x => x.length + (Nat.log 2 (x.length + 1) + 1) ^ k *
        ((J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1)) := by
  obtain ⟨k, hk⟩ := exists_computableInO_cutDiagonal
  refine ⟨k, fun {J} hJ => ?_⟩
  have hℓ : ComputableInOWithOutput (fun x : List Bool => Nat.size x.length) encBits encNat
      (fun x => x.length + J x.length) fun x => x.length + J x.length :=
    (((ComputableInPolyTime.nat_inO (ComputableInPolyTime.unary_to_binary.comp
      ComputableInPolyTime.binary_size)).comp ComputableInOWithOutput.lengthNat).mono 2
      (fun x => by omega) fun x => by omega)
  have hJ' := hJ.computableInO.mono_le (T' := fun x => x.length + J x.length)
    (S' := fun x => x.length + J x.length) (fun x => Nat.le_add_left _ _)
    (fun x => Nat.le_add_left _ _)
  rw [timeDiagonal_eq_cutDiagonal]
  refine ((hk (T := fun n => n + J n) hℓ hJ').mono (2 ^ k + 3) (fun x => ?_) fun x => ?_)
  all_goals
    have hsize : Nat.size x.length + 1 ≤ 2 * (Nat.log 2 (x.length + 1) + 1) := by
      have : Nat.size x.length ≤ Nat.log 2 (x.length + 1) + 1 := by nat_log
      omega
    have hY1 : J x.length + 1 ≤ (J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hΛ0 : 1 ≤ Nat.log 2 (x.length + 1) + 1 := Nat.le_add_left _ _
    generalize (J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1) = Y at hY1 ⊢
    generalize Nat.log 2 (x.length + 1) + 1 = Λ at hsize hΛ0 ⊢
    generalize Nat.size x.length = s at hsize ⊢
    generalize J x.length = Jn at hY1 ⊢
    generalize x.length = n
    have h₁ : (s + 1) ^ k ≤ 2 ^ k * Λ ^ k := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hsize k
    have hΛ1 : 1 ≤ Λ ^ k := Nat.one_le_pow _ _ hΛ0
    have h₂ : Y ≤ Λ ^ k * Y := Nat.le_mul_of_pos_left _ hΛ1
    have h₃ := Nat.mul_le_mul_right Y h₁
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e₁ : (2 ^ k + 3) * (n + Λ ^ k * Y + 1) =
        2 ^ k * n + 3 * n + 2 ^ k * (Λ ^ k * Y) + 3 * (Λ ^ k * Y) + 2 ^ k + 3 := by ring
    have e₂ : 2 ^ k * Λ ^ k * Y = 2 ^ k * (Λ ^ k * Y) := by ring
    omega

/-- The problem of the clocked diagonal is decidable within time
`O(n + (log (n + 1) + 1) ^ k * (J n + 1) * (log (J n + 1) + 1))`, for an absolute constant `k`. -/
theorem exists_setOf_timeDiagonal_mem_DTIME_polylog : ∃ k, ∀ {J : ℕ → ℕ}, TimeConstructible J →
    {x | timeDiagonal J x = true} ∈ DTIME encBits fun n =>
      n + (Nat.log 2 (n + 1) + 1) ^ k * ((J n + 1) * (Nat.log 2 (J n + 1) + 1)) := by
  obtain ⟨k, hk⟩ := exists_computableInO_timeDiagonal_polylog
  exact ⟨k, fun hJ => setOf_mem_DTIME_of_computableInO (hk hJ) fun _ => le_rfl⟩

/-! ### The time hierarchy theorem -/

/-- **Time-class noninclusion from a clock, with a polylogarithmic gap.** Infinitely many favorable
lengths for each constant suffice to separate the upper class from `DTIME f`. -/
theorem exists_DTIME_not_subset_DTIME_of_clock_polylog : ∃ k, ∀ {f g J : ℕ → ℕ},
    TimeConstructible J → (∀ c, ∃ᶠ n in atTop, c * f n + c ≤ J n) →
    (∀ᶠ n in atTop,
      n + (Nat.log 2 (n + 1) + 1) ^ k * ((J n + 1) * (Nat.log 2 (J n + 1) + 1)) ≤ g n) →
    ¬DTIME encBits g ⊆ DTIME encBits f := by
  obtain ⟨k, hk⟩ := exists_setOf_timeDiagonal_mem_DTIME_polylog
  exact ⟨k, fun hJ hfJ hg h => setOf_timeDiagonal_notMem_DTIME_of_frequently_le hfJ
    (h (DTIME_mono_of_eventually_le hg (hk hJ)))⟩

/-- **A hierarchy for irregular bounds, with a polylogarithmic gap.** The clock must dominate the
lower bound only infinitely often for each constant; eventual `f ≤ g` supplies the inclusion. -/
theorem exists_DTIME_ssubset_DTIME_of_frequently_clock_polylog : ∃ k, ∀ {f g J : ℕ → ℕ},
    TimeConstructible J → (∀ c, ∃ᶠ n in atTop, c * f n + c ≤ J n) →
    (∀ᶠ n in atTop, f n ≤ g n) →
    (∀ᶠ n in atTop,
      n + (Nat.log 2 (n + 1) + 1) ^ k * ((J n + 1) * (Nat.log 2 (J n + 1) + 1)) ≤ g n) →
    DTIME encBits f ⊂ DTIME encBits g := by
  obtain ⟨k, hk⟩ := exists_DTIME_not_subset_DTIME_of_clock_polylog
  exact ⟨k, fun hJ hfJ hfg hg => ⟨DTIME_mono_of_eventually_le hfg, hk hJ hfJ hg⟩⟩

/-- **The time hierarchy theorem for a clock, with a polylogarithmic gap.** There is an absolute
constant `k` such that, if a time-constructible clock `J` eventually exceeds every `c * f n + c`,
then `DTIME f` is strictly contained in every `DTIME g` with
`n + (log (n + 1) + 1) ^ k * (J n + 1) * (log (J n + 1) + 1) ≤ g n` eventually
[Arora and Barak, Theorem 3.1][AroraBarak09]. -/
theorem exists_DTIME_ssubset_DTIME_of_clock_polylog : ∃ k, ∀ {f g J : ℕ → ℕ},
    TimeConstructible J → (∀ c, ∀ᶠ n in atTop, c * f n + c ≤ J n) →
    (∀ᶠ n in atTop,
      n + (Nat.log 2 (n + 1) + 1) ^ k * ((J n + 1) * (Nat.log 2 (J n + 1) + 1)) ≤ g n) →
    DTIME encBits f ⊂ DTIME encBits g := by
  obtain ⟨k, hk⟩ := exists_DTIME_ssubset_DTIME_of_frequently_clock_polylog
  refine ⟨k, fun {f g J} hJ hfJ hg => hk hJ (fun c => (hfJ c).frequently) ?_ hg⟩
  filter_upwards [hfJ 1, hg] with n h₁ h₂
  have : J n + 1 ≤ (Nat.log 2 (n + 1) + 1) ^ k * ((J n + 1) * (Nat.log 2 (J n + 1) + 1)) :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _)))
  omega

/-- The bound of the clocked diagonal for the logarithmic clock `m * (Nat.size m + 1)` of an
at-least-linear `m = f n` is within `(m + 1) * (log (m + 1) + 1) ^ (k + 5)`. -/
private theorem logClockBound_le (k : ℕ) {n m : ℕ} (hnm : n ≤ m) (hm : 1 ≤ m) :
    n + (Nat.log 2 (n + 1) + 1) ^ k * ((m * (Nat.size m + 1) + 1) *
      (Nat.log 2 (m * (Nat.size m + 1) + 1) + 1)) ≤
      (m + 1) * (Nat.log 2 (m + 1) + 1) ^ (k + 5) := by
  set ℓ := Nat.log 2 (m + 1) + 1 with hℓ
  have hℓ2 : 2 ≤ ℓ := by nat_log
  have hsize : Nat.size m ≤ ℓ := by nat_log
  have hsm : Nat.size m ≤ m := by nat_log
  have hJ₁ : m * (Nat.size m + 1) + 1 ≤ (m + 1) * (2 * ℓ) := by
    have := Nat.mul_le_mul_left m (Nat.add_le_add_right hsize 1)
    nlinarith
  have hJ₂ : m * (Nat.size m + 1) + 1 ≤ (m + 1) ^ 2 := by
    have := Nat.mul_le_mul_left m (Nat.add_le_add_right hsm 1)
    nlinarith
  have hlogJ : Nat.log 2 (m * (Nat.size m + 1) + 1) + 1 ≤ 2 * ℓ := by
    have : Nat.log 2 (m * (Nat.size m + 1) + 1) < 2 * (Nat.log 2 (m + 1) + 1) := by nat_log
    omega
  have hlogn : (Nat.log 2 (n + 1) + 1) ^ k ≤ ℓ ^ k :=
    Nat.pow_le_pow_left (by nat_log) k
  have hP : m + 1 ≤ (m + 1) * ℓ ^ (k + 2) :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have h8 : 8 * ((m + 1) * ℓ ^ (k + 2)) ≤ (m + 1) * ℓ ^ (k + 5) := by
    have : 2 ^ 3 ≤ ℓ ^ 3 := Nat.pow_le_pow_left hℓ2 3
    calc 8 * ((m + 1) * ℓ ^ (k + 2)) ≤ ℓ ^ 3 * ((m + 1) * ℓ ^ (k + 2)) :=
          Nat.mul_le_mul_right _ this
      _ = (m + 1) * ℓ ^ (k + 5) := by ring
  calc n + (Nat.log 2 (n + 1) + 1) ^ k * ((m * (Nat.size m + 1) + 1) *
        (Nat.log 2 (m * (Nat.size m + 1) + 1) + 1))
      ≤ m + ℓ ^ k * (((m + 1) * (2 * ℓ)) * (2 * ℓ)) :=
        Nat.add_le_add hnm (Nat.mul_le_mul hlogn (Nat.mul_le_mul hJ₁ hlogJ))
    _ = m + 4 * ((m + 1) * ℓ ^ (k + 2)) := by ring
    _ ≤ (m + 1) * ℓ ^ (k + 5) := by omega

/-- **The time hierarchy theorem, with a polylogarithmic gap.** There is an absolute constant `k`
such that, if `f` is time-constructible and `n ≤ f n`, then `DTIME f` is strictly contained in
every `DTIME g` with `(f n + 1) * (log (f n + 1) + 1) ^ k ≤ g n` eventually
[Arora and Barak, Theorem 3.1][AroraBarak09], [Sipser, Theorem 9.10][Sipser2013]. The gap is a
polylogarithmic factor; for the textbook `f n * log (f n) = o(g n)` see
`Cslib.Complexity.DTIME_ssubset_DTIME_of_isLittleO`. -/
theorem exists_DTIME_ssubset_DTIME_polylog : ∃ k, ∀ {f g : ℕ → ℕ}, TimeConstructible f →
    (∀ n, n ≤ f n) → (∀ᶠ n in atTop, (f n + 1) * (Nat.log 2 (f n + 1) + 1) ^ k ≤ g n) →
    DTIME encBits f ⊂ DTIME encBits g := by
  obtain ⟨k, hk⟩ := exists_DTIME_ssubset_DTIME_of_clock_polylog
  refine ⟨k + 5, fun {f g} hf hn hg =>
    hk hf.mul_size_succ (eventually_mul_add_le_mul_size_succ hn) ?_⟩
  filter_upwards [hg, eventually_ge_atTop 1] with n h h₁
  exact (logClockBound_le k (hn n) (h₁.trans (hn n))).trans h

end Cslib.Complexity
