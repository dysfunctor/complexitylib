/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels, vhalan anandarajah. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels, vhalan anandarajah
-/

module
-- upstream: local-only (tests)

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.Examples
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime
import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
import CslibFrontier.Computability.Complexity.Classes.Padding.NondeterministicExponential
import CslibFrontier.Computability.Complexity.Classes.Time.QuantitativeReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Foundations.Data.Nat.LogStar
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime

/-!
# Time Hierarchy, Padding, Infinitely-Often, and Quantitative Reduction Witnesses

Consolidated concrete witnesses for advice framing, `log*` values, infinitely-often boundaries,
polynomial padding, and clock budgets.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.AdviceTime

open Cslib.Complexity

-- Input-first advice framing: `delimit x ++ advice x.length`.
example : encWithAdvice (fun n => List.replicate n true) [] = [false] := rfl
example : encWithAdvice (fun _ => [false, true]) [true] = [true, true, false, false, true] := rfl

example (J α β : ℕ → ℕ) : adviceTimeDiagonal J α β [] = false := by simp

example : AdviceTime.decodePaddedDesc [false, false, true, true, false] = [true, false] := rfl

example :
    AdviceTime.universalAccepts ([1], true) = true ∧
      AdviceTime.universalAccepts ([0], true) = false ∧
      AdviceTime.universalAccepts ([1], false) = false :=
  ⟨rfl, rfl, rfl⟩

example :
    Cslib.BitString.enumList 2 = [[false, false], [true, false], [false, true], [true, true]] :=
  rfl

example :
    adviceTimeDiagonal (fun _ => 0) (fun _ => 0) (fun _ => 0) [true, false] = false :=
  adviceTimeDiagonal_eq_false_of_lt (by decide)

example :
    AdviceTime.candEval [true] [false] 1 0 [false, true, false] = false := rfl

end CslibFrontierTests.AdviceTime

namespace CslibFrontierTests.LinearNondeterministicTime

example : Nat.logStar 0 = 0 := rfl
example : Nat.logStar 1 = 0 := rfl
example : Nat.logStar 2 = 1 := rfl
example : Nat.logStar 4 = 2 := rfl
example : Nat.logStar 16 = 3 := rfl
example : Nat.twoTower 4 = 65536 := rfl
example : Nat.logStar 65536 = 4 := Nat.logStar_twoTower 4

end CslibFrontierTests.LinearNondeterministicTime

namespace CslibFrontierTests.Computability.Complexity.Classes.InfinitelyOften

open Cslib.Complexity Filter Turing.MultiTapeTM

/-- Bitstrings of even length. -/
def evenLen : Set (List Bool) := {x | x.length % 2 = 0}

/-- Because `encBool` encodes every Boolean to a length-1 word, no class is inhabited at lengths
`n ≥ 2`, so `InfinitelyOften encBool C` is empty rather than collapsing to `Set.univ`. -/
theorem encBool_not_mem_InfinitelyOften (C : Set (Set Bool)) (A : Set Bool) :
    A ∉ InfinitelyOften encBool C := by
  rintro ⟨B, -, hio⟩
  obtain ⟨n, hn, ⟨b, hb⟩, -⟩ := (frequently_atTop.mp hio) 2
  have hlen : (encBool b).length = 1 := rfl
  omega

/-- On `encBits`, the parity language `evenLen` agrees with `Set.univ` on all even lengths. -/
theorem evenLen_mem_InfinitelyOften : evenLen ∈ InfinitelyOften encBits {Set.univ} := by
  refine ⟨Set.univ, rfl, frequently_atTop.mpr fun N => ?_⟩
  refine ⟨2 * N, by omega, ⟨List.replicate (2 * N) false, ?_⟩, fun x hx => ?_⟩
  · simp
  · simp only [encBits_apply] at hx
    simp [evenLen, hx]

/-- `ofSet_mem_InfinitelyOftenPromise` on `evenLen`. -/
theorem evenLen_mem_InfinitelyOftenPromise :
    PromiseProblem.ofSet evenLen ∈ InfinitelyOftenPromise encBits {Set.univ, ∅} := by
  rw [ofSet_mem_InfinitelyOftenPromise]
  obtain ⟨B, hB, hio⟩ := evenLen_mem_InfinitelyOften
  exact ⟨B, Or.inl hB, hio⟩

/-- `Set.univ` is not in `InfinitelyOften encBits {∅}` because every length slice is inhabited. -/
theorem univ_not_mem_InfinitelyOften_empty :
    (Set.univ : Set (List Bool)) ∉ InfinitelyOften encBits {∅} := by
  rintro ⟨B, hB, hio⟩
  subst hB
  obtain ⟨n, -, -, hagree⟩ := (frequently_atTop.mp hio) 0
  exact (hagree (List.replicate n false) (by simp)).mp (Set.mem_univ _)

/-- The empty language belongs to `SUBEXP encBits`. -/
theorem empty_mem_SUBEXP : (∅ : Set (List Bool)) ∈ SUBEXP encBits := by
  rw [mem_SUBEXP_iff]
  intro ε _
  obtain ⟨c, hc⟩ := computableInTimeAndSpace_of_const (encIn := encBits) (encOut := encBool) false
  refine mem_DTIME_iff_exists_space.mpr ⟨0, c, fun _ => 0, decidableInTimeAndSpace_iff.mpr
    ⟨Function.const (List Bool) false, ?_, fun _ => by simp⟩⟩
  simpa only [Nat.zero_mul, Nat.zero_add] using hc

end CslibFrontierTests.Computability.Complexity.Classes.InfinitelyOften

namespace CslibFrontierTests.Computability.Complexity.Classes.Padding.NondeterministicExponential

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- The language of all words is in `NTIME (2 ^ n ^ 1)`. -/
theorem univ_mem_NTIME_two_pow :
    (Set.univ : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ n ^ 1) := by
  obtain ⟨j, hj⟩ := mem_P_iff_exists_mem_DTIME.1 (univ_mem_P (enc := encBits))
  obtain ⟨C, hC⟩ := Cslib.PolynomiallyBounded.exists_le_mul_two_pow
    (p := fun n => n ^ j) (by fun_prop)
  refine NTIME_mono_of_le_mul_add (C := C) (fun n => ?_) (DTIME_subset_NTIME hj)
  have := hC n
  simp only [pow_one]
  omega

/-- **The padded language of `univ` is in `NTIME (2 ^ n)`.** -/
theorem padded_univ_mem_NTIME :
    polynomialPadded Set.univ (1 + 1) ∈ NTIME encBits (fun n => 2 ^ n) :=
  polynomialPadded_mem_NTIME_two_pow univ_mem_NTIME_two_pow

/-- A word `delimit [true] ++ 1 ^ 4` is long enough: `(1 + 1) ^ 2 ≤ 4`. -/
example : delimit [true] ++ List.replicate 4 true ∈ polynomialPadded Set.univ (1 + 1) :=
  (delimit_append_replicate_mem_polynomialPadded_iff (by norm_num)).2 trivial

/-- The decoder is total: `[true]` has no terminating frame bit, yet `undelimit [true] = []` and
`(0 + 1) ^ 2 ≤ 1`, so `[true]` is in the padded language of `univ`. -/
example : [true] ∈ polynomialPadded Set.univ (1 + 1) :=
  mem_polynomialPadded_iff.2 ⟨by decide, trivial⟩

/-- The empty word is not padded to the length `(0 + 1) ^ 2`. -/
example : ([] : List Bool) ∉ polynomialPadded Set.univ (1 + 1) := by
  simp

/-- Padding is not trivial: `delimit y`, `|y| = 3`, with one padding bit is shorter than `4 ^ 2`. -/
example :
    delimit [true, true, true] ++ List.replicate 1 true ∉ polynomialPadded Set.univ (1 + 1) := by
  intro h
  have := (mem_polynomialPadded_iff.1 h).1
  rw [undelimit_delimit_append] at this
  simp at this

end CslibFrontierTests.Computability.Complexity.Classes.Padding.NondeterministicExponential

namespace CslibFrontierTests.QuantitativeReduction

open Cslib.Complexity Turing.MultiTapeTM

example {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℕ, ∀ n : ℕ, (n + 1) + (n + 1) ^ d ≤ C * (n + 1) ^ d + C :=
  (clockBudget_iff id id (fun n => n + 1) hd).mpr ⟨1, 1, fun n => by
    simp only [id_eq, one_mul, le_refl, and_true]
    have h := Nat.pow_le_pow_right (Nat.succ_pos n) hd
    simp only [pow_one, Nat.succ_eq_add_one] at h
    omega⟩

example {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∃ C : ℕ, ∀ n : ℕ, ((n + 1) ^ 2 + 1) ^ d ≤ C * (n + 1) ^ d + C := by
  intro h
  have budget : ∃ C : ℕ, ∀ n : ℕ, 0 + ((n + 1) ^ 2 + 1) ^ d ≤ C * (n + 1) ^ d + C := by
    simpa only [Nat.zero_add] using h
  obtain ⟨_, B, bound⟩ :=
    (clockBudget_iff id (fun n => (n + 1) ^ 2) (fun _ => 0) hd).mp budget
  have hB : (B + 1) ^ 2 + 1 ≤ B * (B + 1) := (bound B).2
  nlinarith

-- The encoded copy has a native machine certificate and linear output growth.
private theorem copyDegrees (L : Set (List Bool)) :
    TimedReductionDegrees encBits encBits L L 1 1 := by
  refine timedReductionDegrees_of_polylog (p := 0) (q := 0) (A := 1) (D := 1)
    (by norm_num) (by norm_num) (fun _ => Iff.rfl)
    (ComputableInOWithOutput.id' (encMid := encBits)) ?_
  intro input
  simp [Real.rpow_one]

example (L : Set (List Bool)) (hard : L ∉ DTIME encBits (realPowerClock 2)) :
    L ∉ DTIME encBits (realPowerClock 1) :=
  transfer_time_exclusion (by norm_num) (by norm_num) (by norm_num) (copyDegrees L) hard

end CslibFrontierTests.QuantitativeReduction

namespace CslibFrontierTests.ContinuousTimeMax

open Cslib.Complexity Cslib.Complexity.ContinuousTime Turing.MultiTapeTM

private def sampleMax : MaxInstance where
  entries := [100, 300, 200]
  two_le_length := by decide
  pos i := by fin_cases i <;> decide
  maxIdx := 1
  strict_max j hj := by fin_cases j <;> first | exact absurd rfl hj | decide

private def sampleBoundedMax : BoundedMaxInstance 5 where
  entries := [2, 5, 1]
  two_le_length := by decide
  pos i := by fin_cases i <;> decide
  maxIdx := 1
  strict_max j hj := by fin_cases j <;> first | exact absurd rfl hj | decide
  le_bound i := by fin_cases i <;> decide

private def sampleMaxZero : MaxInstance where
  entries := [500, 100, 200]
  two_le_length := by decide
  pos i := by fin_cases i <;> decide
  maxIdx := 0
  strict_max j hj := by fin_cases j <;> first | exact absurd rfl hj | decide

private def sampleBoundedMaxZero : BoundedMaxInstance 5 where
  entries := [5, 2, 1]
  two_le_length := by decide
  pos i := by fin_cases i <;> decide
  maxIdx := 0
  strict_max j hj := by fin_cases j <;> first | exact absurd rfl hj | decide
  le_bound i := by fin_cases i <;> decide

example : maxIndexFun sampleMax = 1 := rfl
example : boundedMaxIndexFun 5 sampleBoundedMax = 1 := rfl
example : maxIndicatorParams sampleMax ⟨0, by decide⟩ = 2 := rfl
example : maxIndicatorParams sampleMax ⟨1, by decide⟩ = 3 := rfl
example : sampleMax ∉ maxZeroLang := by simp [maxZeroLang, sampleMax]
example : maxRefInstance ∉ maxZeroLang := by simp [maxZeroLang, maxRefInstance]
example : sampleMaxZero ∈ maxZeroLang := rfl
example : sampleBoundedMax ∉ boundedMaxZeroLang 5 := by
  simp [boundedMaxZeroLang, sampleBoundedMax]
example : sampleBoundedMaxZero ∈ boundedMaxZeroLang 5 := rfl

end CslibFrontierTests.ContinuousTimeMax
