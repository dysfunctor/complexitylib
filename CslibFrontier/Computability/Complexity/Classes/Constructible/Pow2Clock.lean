/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Constructible
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Foundations.Data.Nat.Doubling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounded power-of-two rational clocks

Defines `Cslib.Complexity.pow2CeilClock E D n = 2 ^ ((E * (n + 1).size + D - 1) / D + 1)`, a
linear-time computable power-of-two upper approximation to `(n + 1) ^ (E / D)`. Used by
counting-hierarchy rational slowdown (`Cslib.Complexity.MajKTIME_rational_subset_PPTIME_succ_pow`)
and rational time–space padding constructions (#2896).

## Main definitions

* `Cslib.Complexity.pow2CeilClock`: rounded power-of-two clock approximating `(n + 1) ^ (E / D)`.

## Main results

* `Cslib.Complexity.pow_le_pow2CeilClock_pow`: `(n + 1) ^ E ≤ (pow2CeilClock E D n) ^ D`.
* `Cslib.Complexity.pow2CeilClock_pow_le`:
  `(pow2CeilClock E D n) ^ D ≤ 2 ^ (E + 2 * D) * (n + 1) ^ E`.
* `Cslib.Complexity.pow2CeilClock_inO`: linear-time binary computability of `pow2CeilClock E D |z|`.
* `Cslib.Complexity.pow2CeilClock_unary_inO`: unary computability in time `O(|z| + clock |z|)`.
* `Cslib.Complexity.timeConstructible_pow2CeilClock`: `TimeConstructible (pow2CeilClock E D)` for
  `0 < D ≤ E`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Rounded power-of-two upper bound `2 ^ ((E * (n + 1).size + D - 1) / D + 1)` on
`(n + 1) ^ (E / D)`. -/
@[expose] def pow2CeilClock (E D n : ℕ) : ℕ :=
  2 ^ ((E * (n + 1).size + D - 1) / D + 1)

/-- Lower bound: `(n + 1) ^ E ≤ (pow2CeilClock E D n) ^ D`. -/
theorem pow_le_pow2CeilClock_pow {E D : ℕ} (hD : 0 < D) (n : ℕ) :
    (n + 1) ^ E ≤ (pow2CeilClock E D n) ^ D := by
  unfold pow2CeilClock
  rw [← pow_mul]
  set m := (E * (n + 1).size + D - 1) / D + 1
  have hdiv : E * (n + 1).size ≤ m * D := by
    have h1 := Nat.div_add_mod (E * (n + 1).size + D - 1) D
    have h2 := Nat.mod_lt (E * (n + 1).size + D - 1) hD
    have h3 : m * D = D * ((E * (n + 1).size + D - 1) / D) + D := by
      dsimp only [m]
      ring
    omega
  calc (n + 1) ^ E ≤ (2 ^ (n + 1).size) ^ E := Nat.pow_le_pow_left (Nat.lt_size_self _).le E
    _ = 2 ^ (E * (n + 1).size) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ (m * D) := Nat.pow_le_pow_right (by omega) hdiv

/-- Upper bound: `(pow2CeilClock E D n) ^ D ≤ 2 ^ (E + 2 * D) * (n + 1) ^ E`. -/
theorem pow2CeilClock_pow_le (E D n : ℕ) :
    (pow2CeilClock E D n) ^ D ≤ 2 ^ (E + 2 * D) * (n + 1) ^ E := by
  unfold pow2CeilClock
  rw [← pow_mul]
  set m := (E * (n + 1).size + D - 1) / D + 1
  have hmD : m * D ≤ E * (n + 1).size + 2 * D := by
    have h1 := Nat.div_mul_le_self (E * (n + 1).size + D - 1) D
    have h2 : m * D = (E * (n + 1).size + D - 1) / D * D + D := by
      dsimp only [m]
      ring
    omega
  have h2sz : 2 ^ (n + 1).size ≤ 2 * (n + 1) := by
    have hle := Nat.two_pow_size_le (n + 1)
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (Nat.size_pos.mpr (Nat.succ_pos n)).ne'
    rw [hk] at hle ⊢
    omega
  calc 2 ^ (m * D) ≤ 2 ^ (E * (n + 1).size + 2 * D) := Nat.pow_le_pow_right (by omega) hmD
    _ = 2 ^ (2 * D) * (2 ^ (n + 1).size) ^ E := by rw [pow_add, pow_mul', Nat.mul_comm]
    _ ≤ 2 ^ (2 * D) * (2 * (n + 1)) ^ E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2sz E)
    _ = 2 ^ (E + 2 * D) * (n + 1) ^ E := by
        rw [mul_pow, pow_add]
        ring

/-- `pow2CeilClock E D |z|` is computable in binary (`encNat`) in linear time `O(|z|)`. -/
theorem pow2CeilClock_inO (E D : ℕ) :
    ComputableInOWithOutput (fun z : List Bool => pow2CeilClock E D z.length) encBits encNat
      (fun z => z.length) (fun z => z.length) := by
  have hn : ComputableInOWithOutput (fun z : List Bool => z.length) encBits encNat
      (fun z => z.length) (fun z => z.length) := ComputableInOWithOutput.lengthNat
  have hsz : ComputableInOWithOutput (fun z : List Bool => (z.length + 1).size) encBits encNat
      (fun z => z.length) (fun z => z.length) := by
    have hsucc := (ComputableInOWithOutput.of_linear ComputableInDegree.natSucc).comp_linear hn
    have hlen := ComputableInOWithOutput.lengthNat.comp_linear
      ((ComputableInOWithOutput.of_eq (encIn := encNat) (encMid := encBits) fun _ =>
        rfl).comp_linear hsucc)
    refine (hlen.of_enc_eq (g := fun z : List Bool => (z.length + 1).size) fun z =>
      congrArg encNat (Nat.size_eq_bits_len (z.length + 1)).symm).mono 8
      (fun z => ?_) (fun z => ?_) <;>
      · have h0 : (encNat (z.length + 1)).length ≤ z.length + 1 := by
          rw [encNat_apply, Nat.size_eq_bits_len]
          exact Nat.size_le_self (z.length + 1)
        have h1 : (encNat z.length).length ≤ z.length := by
          rw [encNat_apply, Nat.size_eq_bits_len]
          exact Nat.size_le_self z.length
        omega
  have hm_pt : ComputableInPolyTime (fun s : ℕ => (E * s + D - 1) / D + 1) encNat encNat := by
    fun_prop
  have hm_nat :
    ComputableInOWithOutput (fun z : List Bool => (E * (z.length + 1).size + D - 1) / D + 1)
      encBits encNat (fun z => z.length) (fun z => z.length) := by
    refine (hm_pt.nat_inO.comp hsz).mono 4 (fun z => ?_) (fun z => ?_) <;>
      · have h1 : (z.length + 1).size ≤ z.length + 1 := Nat.size_le_self _
        omega
  have hm_le (z : List Bool) :
      z.length + ((E * (z.length + 1).size + D - 1) / D + 1) ≤ (E + D + 8) * (z.length + 1) := by
    have h1 : (z.length + 1).size ≤ z.length + 1 := Nat.size_le_self _
    have h2 : (E * (z.length + 1).size + D - 1) / D ≤ E * (z.length + 1).size + D :=
      (Nat.div_le_self _ D).trans (Nat.sub_le _ _)
    nlinarith
  have hm_u :
    ComputableInOWithOutput (fun z : List Bool => (E * (z.length + 1).size + D - 1) / D + 1)
      encBits encUnary (fun z => z.length) (fun z => z.length) :=
    (ComputableInOWithOutput.natToUnary.comp hm_nat).mono (E + D + 8) hm_le hm_le
  have hpow2 :
    ComputableInOWithOutput (fun m : ℕ => 2 ^ m) encUnary encNat (fun m => m) (fun m => m) := by
    simpa only [encUnary_apply, List.length_replicate] using
      (ComputableInDegree.two_pow_length encUnary).inO_one
  exact (hpow2.comp hm_u).mono (E + D + 8) hm_le hm_le

/-- `pow2CeilClock E D |z|` in unary, running in time `O(|z| + pow2CeilClock E D |z|)`. -/
theorem pow2CeilClock_unary_inO (E D : ℕ) :
    ComputableInOWithOutput (fun z : List Bool => pow2CeilClock E D z.length) encBits encUnary
      (fun z => z.length + pow2CeilClock E D z.length)
      (fun z => z.length + pow2CeilClock E D z.length) := by
  have h := ComputableInOWithOutput.natToUnary.comp (pow2CeilClock_inO E D)
  refine h.mono 4 (fun z => ?_) (fun z => ?_) <;> omega

/-- `pow2CeilClock E D` is time-constructible whenever `0 < D ≤ E`. -/
theorem timeConstructible_pow2CeilClock {E D : ℕ} (hD : 0 < D) (hED : D ≤ E) :
    TimeConstructible (pow2CeilClock E D) :=
  TimeConstructible.of_computableInO (s := id) 1 (pow2CeilClock_inO E D)
    (fun x => by
      rw [one_mul]
      exact Nat.le_succ_of_le <| Nat.le_of_succ_le <| (Nat.pow_le_pow_iff_left hD.ne').mp <|
        (Nat.pow_le_pow_right (Nat.succ_pos _) hED).trans (pow_le_pow2CeilClock_pow hD x.length))
    (fun _ => le_rfl)

end Cslib.Complexity
