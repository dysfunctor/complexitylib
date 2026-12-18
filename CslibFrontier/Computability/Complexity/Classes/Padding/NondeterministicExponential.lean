/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Padding.Language
public import CslibFrontier.Computability.Complexity.Classes.Time
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Complexity.Classes.Padding.NondeterministicPolynomial
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import Mathlib.Tactic.Linarith

/-!
# Polynomial padding into nondeterministic exponential and root-exponential time

If `A` is in `NTIME (2 ^ (n ^ k))` with `1 ≤ t`, its polynomially padded language with
exponent `t * (k + 1)` (`Cslib.Complexity.polynomialPadded`) is in `NTIME (2 ^ Nat.nthRoot t n)`
(`Cslib.Complexity.polynomialPadded_mem_NTIME_two_pow_nthRoot`): on a word `x`, decode
`y = undelimit x`, test the padding in quadratic time, then guess a certificate for `y` of length
`2 ^ (|y| ^ k + O(1))`, which is at most a constant times `2 ^ (Nat.nthRoot t |x| / 2)` once
`|x| ≥ (|y| + 1) ^ (t * (k + 1))`. Specializing to `t = 1` gives `NTIME (2 ^ n)`
(`Cslib.Complexity.polynomialPadded_mem_NTIME_two_pow`).

## Main results

* `Cslib.Complexity.polynomialPadded_mem_NTIME_two_pow_nthRoot`: padding into
  `NTIME (2 ^ Nat.nthRoot t n)`.
* `Cslib.Complexity.polynomialPadded_mem_NTIME_two_pow`: padding into `NTIME (2 ^ n)`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Filter

/-- **Padding into nondeterministic time `2 ^ Nat.nthRoot t n`.** If `A` is in nondeterministic
time `O(2 ^ (n ^ k))` with `1 ≤ t`, then its padded language with exponent
`t * (k + 1)` is in nondeterministic time `O(2 ^ Nat.nthRoot t n)`. -/
theorem polynomialPadded_mem_NTIME_two_pow_nthRoot {A : Set (List Bool)} {t k : ℕ}
    (ht : 1 ≤ t) (hA : A ∈ NTIME encBits (fun n => 2 ^ n ^ k)) :
    polynomialPadded A (t * (k + 1)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) := by
  classical
  obtain ⟨V, c, hV, hc⟩ := exists_verifier_of_mem_NTIME hA
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos ht (Nat.succ_pos k)).ne'
  let guard (x : List Bool) : Bool := decide (((undelimit x).length + 1) ^ (p + 1) ≤ x.length)
  let e (x : List Bool) : ℕ := (undelimit x).length ^ k + (c + 1)
  let ℓ (x : List Bool) : ℕ := if guard x then 2 ^ e x else 0
  let V' (q : List Bool × List Bool) : Bool := if guard q.1 then V (undelimit q.1, q.2) else false
  have hL (m : ℕ) : c * 2 ^ m ^ k + c ≤ 2 ^ (m ^ k + (c + 1)) := by
    have h1 : c * (2 ^ m ^ k + 1) ≤ 2 ^ c * (2 * 2 ^ m ^ k) :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le <| by
        have := @Nat.one_le_two_pow (m ^ k)
        omega
    linarith [show 2 ^ c * (2 * 2 ^ m ^ k) = 2 ^ (m ^ k + (c + 1)) by ring]
  rw [hp, polynomialPadded_eq_setOf_exists (t := fun n => 2 ^ n ^ k)
    (Lc := fun m => 2 ^ (m ^ k + (c + 1))) hc hL]
  obtain ⟨Te, _, hTe, -, heO⟩ :=
    (by fun_prop : ComputableInPolyTime e encBits encUnary).exists_computableInO
  obtain ⟨Ce, de, hTe_le⟩ := hTe.exists_le
  have hguard := computableInO_polynomialPaddingGuard (p + 1)
  have hℓ := hguard.ite (ComputableInOWithOutput.unary_two_pow.comp heO)
    (ComputableInOWithOutput.const (encIn := encBits) (encMid := encUnary) 0)
  have hV' := (hguard.comp (ComputableInOWithOutput.fst encBits encBits)).ite
    (hV.comp
      ((ComputableInOWithOutput.undelimit.comp (ComputableInOWithOutput.fst encBits encBits)).prod
      (ComputableInOWithOutput.snd encBits encBits)))
    (ComputableInOWithOutput.const (encIn := encProd encBits encBits) (encMid := encBool) false)
  let Dq : ℕ := de + 2
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (Nat.eventually_mul_pow_le_two_pow_nthRoot ht (14 + Ce) Dq)
  let CQ : ℕ := (14 + Ce) * (N₀ + 1) ^ Dq + 1
  refine setOf_exists_mem_NTIME (ℓ := ℓ) (V := V') hℓ hV'
    (C := CQ + 4 ^ (c + 2) + 16 * 2 ^ (c + 1)) fun x w hw => ?_
  simp only [Function.comp_apply, encBits_apply, length_encProd] at hw ⊢
  set n := x.length with hn
  set m := (undelimit x).length with hm
  have hmn : m ≤ n := length_undelimit_le x
  have hQ : (14 + Ce) * (n + 1) ^ Dq ≤ CQ * 2 ^ Nat.nthRoot t n := by
    by_cases hn₀ : N₀ ≤ n
    · exact (hN₀ n hn₀).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · exact ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) Dq)).trans
        (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
  have hsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hsqD : (n + 1) ^ 2 ≤ (n + 1) ^ Dq := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hTe_b : Te x ≤ Ce * (n + 1) ^ Dq :=
    (hTe_le x).trans (Nat.mul_le_mul_left Ce (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  by_cases hg : (m + 1) ^ (p + 1) ≤ n
  · simp only [ℓ, guard, ← hn, ← hm, decide_eq_true_eq, hg, ↓reduceIte] at hw ⊢
    have h2mk : 2 ^ (2 * m ^ k) ≤ 4 * 2 ^ Nat.nthRoot t n := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using Nat.le_mul_of_pos_right 4 (Nat.one_le_two_pow (n := Nat.nthRoot t n))
      · have hmk : 2 * m ^ k ≤ Nat.nthRoot t n := by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · simp [h0, Nat.zero_pow hk]
          · refine ((Nat.mul_le_mul (by omega : 2 ≤ m + 1)
                (Nat.pow_le_pow_left (by omega : m ≤ m + 1) k)).trans_eq
              (pow_succ' (m + 1) k).symm).trans ((Nat.le_nthRoot_iff (by omega)).2 ?_)
            rwa [← pow_mul, mul_comm (k + 1) t, hp]
        exact (Nat.pow_le_pow_right (by norm_num) hmk).trans (Nat.le_mul_of_pos_left _ (by omega))
    have h2e : 2 ^ e x ≤ 4 * 2 ^ (c + 1) * 2 ^ Nat.nthRoot t n := by
      rw [show e x = m ^ k + (c + 1) from rfl, pow_add, Nat.mul_comm,
        show 4 * 2 ^ (c + 1) * 2 ^ Nat.nthRoot t n = 2 ^ (c + 1) * (4 * 2 ^ Nat.nthRoot t n) by
          ring]
      exact Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right (by norm_num) (by omega : m ^ k ≤ 2 * m ^ k)).trans h2mk)
    have h4e : (e x + 1) * 2 ^ e x ≤ 4 ^ (c + 2) * 2 ^ Nat.nthRoot t n := by
      have h1 : (e x + 1) * 2 ^ e x ≤ 4 ^ (c + 1) * 2 ^ (2 * m ^ k) :=
        (Nat.mul_le_mul_right _ (e x).lt_two_pow_self).trans_eq <| by
          rw [show e x = m ^ k + (c + 1) from rfl, show (4 : ℕ) = 2 ^ 2 from rfl,
            ← pow_mul, ← pow_add, ← pow_add]
          congr 1
          ring
      exact h1.trans ((Nat.mul_le_mul_left _ h2mk).trans_eq (by ring))
    nlinarith [Nat.zero_le (CQ + 4 ^ (c + 2) + 16 * 2 ^ (c + 1))]
  · simp only [ℓ, guard, ← hn, ← hm, decide_eq_true_eq, hg, ↓reduceIte] at hw ⊢
    rw [hw]
    nlinarith [Nat.zero_le ((4 ^ (c + 2) + 16 * 2 ^ (c + 1)) * 2 ^ Nat.nthRoot t n),
      Nat.zero_le (CQ + 4 ^ (c + 2) + 16 * 2 ^ (c + 1))]

/-- **Padding into nondeterministic time `2 ^ n`.** If `A` is in nondeterministic time
`O(2 ^ (n ^ k))`, then its padded language with exponent `k + 1` is in
nondeterministic time `O(2 ^ n)`. Membership is decided through the total decoder `undelimit`, which
reads pairs `true, b` from the start of a word and stops at the first other symbol or at the end,
so every word decodes: `x` is in the padded language exactly when `undelimit x ∈ A` and
`((undelimit x).length + 1) ^ (k + 1) ≤ x.length`. A word `delimit y ++ 1 ^ L` is one such word; a
word with no terminating frame bit is another, e.g. `[true]` decodes to `[]` and lies in
`polynomialPadded Set.univ 2`. -/
theorem polynomialPadded_mem_NTIME_two_pow {A : Set (List Bool)} {k : ℕ}
    (hA : A ∈ NTIME encBits (fun n => 2 ^ n ^ k)) :
    polynomialPadded A (k + 1) ∈ NTIME encBits (fun n => 2 ^ n) := by
  have h1 (n : ℕ) : Nat.nthRoot 1 n = n := by
    have hle : (Nat.nthRoot 1 n) ^ 1 ≤ n := Nat.pow_nthRoot_le (Or.inl one_ne_zero)
    have hlt : n < (Nat.nthRoot 1 n + 1) ^ 1 := Nat.lt_pow_nthRoot_add_one one_ne_zero n
    rw [pow_one] at hle hlt
    omega
  simpa only [one_mul, h1] using polynomialPadded_mem_NTIME_two_pow_nthRoot le_rfl hA

end Cslib.Complexity
