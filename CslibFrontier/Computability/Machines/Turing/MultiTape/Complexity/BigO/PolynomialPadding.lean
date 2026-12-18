/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import Mathlib.Tactic.Linarith

/-!
# Polynomial padding with explicit native costs

Writing a polynomial number of padding bits and checking that an input is sufficiently padded
have independent native machine certificates. The test only compares lengths; it does not run
the algorithm on the unpadded word. This lets padding arguments charge a slow computation only
on inputs long enough to pay for it.

## Main results

* `Turing.MultiTapeTM.computableInO_polynomialPadding`: append `(n + 1) ^ k` bits to a framed
  word in time `O((n + 1) ^ (2 * k))` and space `O((n + 1) ^ k)`, for `k ≥ 1`.
* `Turing.MultiTapeTM.computableInO_unary_roundedPower`: write the rounded power
  `2 ^ (k * Nat.size (n + 1) + s)` of a binary natural in unary in time `O((n + 1) ^ (k + 1))`.
* `Turing.MultiTapeTM.exists_computableInO_replicate_size`: write `e * Nat.size (n + 1) + s` ones
  for a unary `n`, within a degree that depends on neither `e` nor `s`.
* `Turing.MultiTapeTM.computableInO_roundedPolynomialPadding`: round the padding length up to
  `2 ^ (k * Nat.size (n + 1))` and write it in time `O((n + 1) ^ (k + 1))`.
* `Turing.MultiTapeTM.ComputableInOWithOutput.undelimit`: read the word framed at the start of a
  word, in
  linear time and space.
* `Turing.MultiTapeTM.computableInO_polynomialPaddingGuard`: compare the `k`th power of the
  decoded word length plus one with the full input length in quadratic time and linear space.

The binary arithmetic is polynomial in its bit length, hence linear in its numeric input by
`ComputableInPolyTime.nat_inO` and `ComputableInPolyTime.natPair_inO`. The padding length is
written in unary by `ComputableInOWithOutput.natToUnary`.
Rounding the length permits repeated unary doubling, whose cost is linear in the output
length times the number of doublings.
-/

public section

namespace Turing.MultiTapeTM

private theorem computableInO_length_succ_pow (k : ℕ) :
    ComputableInOWithOutput (fun x : List Bool => (x.length + 1) ^ k) encBits encNat
      (fun x => (x.length + 1) ^ 2) (fun x => x.length + 1) := by
  have hp : ComputableInPolyTime (fun n : ℕ => (n + 1) ^ k) encNat encNat :=
    ComputableInPolyTime.binary_pow' (by fun_prop) (.const k)
  have h := hp.nat_inO.comp ComputableInOWithOutput.lengthNat
  refine h.mono 2 (fun x => ?_) fun x => ?_
  · nlinarith
  · omega

/-- Frame a word and append `(n + 1) ^ k` padding bits, in time quadratic in the padded length
and space linear in it. -/
theorem computableInO_polynomialPadding {k : ℕ} (hk : 1 ≤ k) :
    ComputableInOWithOutput
      (fun x : List Bool => delimit x ++ List.replicate ((x.length + 1) ^ k) true)
      encBits encBits (fun x => (x.length + 1) ^ (2 * k))
      (fun x => (x.length + 1) ^ k) := by
  have hu : ComputableInOWithOutput (fun x : List Bool => List.replicate ((x.length + 1) ^ k) true)
      encBits encBits _ _ :=
    (ComputableInOWithOutput.natToUnary.comp (computableInO_length_succ_pow k)).of_enc_eq fun _ =>
      rfl
  refine .mono (by fun_prop) 8 (fun x => ?_) fun x => ?_
  all_goals
    have hp : x.length + 1 ≤ (x.length + 1) ^ k := Nat.le_self_pow (by omega) _
    dsimp only [Function.comp_apply, id_eq, encBits_apply]
  · have hs := Nat.pow_le_pow_left hp 2
    rw [show 2 * k = k * 2 by omega, pow_mul]
    nlinarith
  · omega

/-- Rounding a power up using the binary size changes it by at most the fixed factor `2 ^ k`.
The use of `n + 1` includes an empty original input. -/
theorem polynomialPaddingPower_bounds (k n : ℕ) :
    (n + 1) ^ k ≤ 2 ^ (k * Nat.size (n + 1)) ∧
      2 ^ (k * Nat.size (n + 1)) ≤ 2 ^ k * (n + 1) ^ k := by
  have hs : 0 < Nat.size (n + 1) := Nat.size_pos.mpr (by omega)
  have hlower : 2 ^ (Nat.size (n + 1) - 1) ≤ n + 1 := Nat.lt_size.mp (by omega)
  have hupper : 2 ^ Nat.size (n + 1) ≤ 2 * (n + 1) := by
    calc
      _ = 2 ^ (Nat.size (n + 1) - 1 + 1) := by congr 1; omega
      _ = 2 ^ (Nat.size (n + 1) - 1) * 2 := by rw [pow_succ]
      _ ≤ (n + 1) * 2 := Nat.mul_le_mul_right 2 hlower
      _ = 2 * (n + 1) := Nat.mul_comm _ _
  rw [Nat.mul_comm k _, pow_mul]
  constructor
  · exact Nat.pow_le_pow_left (Nat.lt_size_self (n + 1)).le k
  · simpa only [mul_pow] using Nat.pow_le_pow_left hupper k

/-- Write the rounded power `2 ^ (k * Nat.size (n + 1) + s)` of a binary natural `n` in unary.
It is at least `2 ^ s * (n + 1) ^ k` and at most `2 ^ (k + s) * (n + 1) ^ k`
(`Turing.MultiTapeTM.polynomialPaddingPower_bounds`). Repeated unary doubling gives time
`O((n + 1) ^ (k + 1))` and space `O((n + 1) ^ k)`, for `k ≥ 1`; the constants depend on `k`
and `s`. -/
theorem computableInO_unary_roundedPower {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    ComputableInOWithOutput (fun n : ℕ => 2 ^ (k * Nat.size (n + 1) + s)) encNat encUnary
      (fun n => (n + 1) ^ (k + 1)) (fun n => (n + 1) ^ k) := by
  have hp : ComputableInPolyTime (fun n : ℕ => k * Nat.size (n + 1) + s) encNat encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const k)
      (ComputableInPolyTime.binary_size.comp (by fun_prop))) (.const s)
  refine (ComputableInOWithOutput.unary_two_pow.comp hp.nat_inO).mono
    ((k + s + 1) * 2 ^ (k + s) + 1)
    (fun n => ?_) fun n => ?_
  all_goals
    have hb := (polynomialPaddingPower_bounds k n).2
    have hp : n + 1 ≤ (n + 1) ^ k := Nat.le_self_pow (by omega) _
    have hN : 2 ^ (k * Nat.size (n + 1) + s) ≤ 2 ^ (k + s) * (n + 1) ^ k := by
      rw [pow_add, pow_add]
      nlinarith [Nat.one_le_two_pow (n := s)]
  · have hsz : k * Nat.size (n + 1) + s + 1 ≤ (k + s + 1) * (n + 1) := by
      have := Nat.size_le_self (n + 1)
      nlinarith
    calc
      _ ≤ (n + 1) ^ (k + 1) + ((k + s + 1) * (n + 1)) * (2 ^ (k + s) * (n + 1) ^ k) :=
        Nat.add_le_add ((Nat.le_succ n).trans (Nat.le_self_pow (by omega) _))
          (Nat.mul_le_mul hsz hN)
      _ = ((k + s + 1) * 2 ^ (k + s) + 1) * (n + 1) ^ (k + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)
  · calc
      _ ≤ (n + 1) ^ k + 2 ^ (k + s) * (n + 1) ^ k :=
        Nat.add_le_add ((Nat.le_succ n).trans hp) hN
      _ = (2 ^ (k + s) + 1) * (n + 1) ^ k := by ring
      _ ≤ _ := by
        apply Nat.mul_le_mul _ (Nat.le_succ _)
        nlinarith [Nat.one_le_two_pow (n := k + s)]

/-- **A binary counter of polynomial size.** `e * Nat.size (n + 1) + s` ones, for a unary `n`, are
written within time and space `O((n + 1) ^ c)`, where the degree `c` depends neither on `e` nor on
`s`, which are constants of the machine. Read least significant bit first, they are the binary
numeral of `2 ^ (e * Nat.size (n + 1) + s) - 1`. -/
theorem exists_computableInO_replicate_size : ∃ c : ℕ, 0 < c ∧ ∀ e s : ℕ,
    ComputableInOWithOutput
      (fun n : ℕ => List.replicate (e * (n + 1).size + s) true) encUnary encBits
      (fun n => (n + 1) ^ c) fun n => (n + 1) ^ c := by
  have hsize : ComputableInPolyTime (fun y : (ℕ × ℕ) × ℕ => (y.2 + 1).size)
      (encProd (encProd encUnary encUnary) encUnary) encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)) (.const 1))
  have hcount : ComputableInPolyTime
      (fun y : (ℕ × ℕ) × ℕ => y.1.1 * (y.2 + 1).size + y.1.2)
      (encProd (encProd encUnary encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (by fun_prop) hsize)
      (by fun_prop)
  obtain ⟨d, _, hd⟩ := hcount.exists_degree
  refine ⟨d + 1, Nat.succ_pos _, fun e s => ?_⟩
  have hid :
    ComputableInOWithOutput (fun n : ℕ => n) encUnary encUnary (fun n => (encUnary n).length)
      fun n => (encUnary n).length := ComputableInOWithOutput.of_eq fun _ => rfl
  have hpair :=
    (ComputableInOWithOutput.const (encIn := encUnary) (encMid := encProd encUnary encUnary)
    (e, s)).prod hid
  refine ((hd.inO.comp' hpair).of_enc_eq (encC := encBits)
    (g := fun n : ℕ => List.replicate (e * (n + 1).size + s) true) fun _ => rfl).mono
    ((4 * e + 2 * s + 4) ^ d + 2) (fun n => ?_) fun n => ?_
  all_goals
    have hlen : (encProd (encProd encUnary encUnary) encUnary ((e, s), n)).length =
        4 * e + 2 * s + 3 + n := by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      omega
    have h1 : (4 * e + 2 * s + 3 + n + 1) ^ d ≤ (4 * e + 2 * s + 4) ^ d * (n + 1) ^ d := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith) _
    have h2 : (n + 1) ^ d ≤ (n + 1) ^ (d + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
    have h3 : n + 1 ≤ (n + 1) ^ (d + 1) := Nat.le_self_pow (by omega) _
    have h4 := Nat.mul_le_mul_left ((4 * e + 2 * s + 4) ^ d) h2
    have h5 := Nat.zero_le ((4 * e + 2 * s + 4) ^ d)
    simp only [encUnary_apply, List.length_replicate, hlen]
    nlinarith

/-- Frame a word and append a rounded polynomial number of padding bits. Repeated unary
doubling gives time `O((n + 1) ^ (k + 1))` while the space remains `O((n + 1) ^ k)`. -/
theorem computableInO_roundedPolynomialPadding {k : ℕ} (hk : 1 ≤ k) :
    ComputableInOWithOutput
      (fun x : List Bool => delimit x ++
        List.replicate (2 ^ (k * Nat.size (x.length + 1))) true)
      encBits encBits (fun x => (x.length + 1) ^ (k + 1))
      (fun x => (x.length + 1) ^ k) := by
  have hu : ComputableInOWithOutput
      (fun x : List Bool => List.replicate (2 ^ (k * Nat.size (x.length + 1))) true)
      encBits encBits _ _ :=
    ((computableInO_unary_roundedPower hk 0).comp ComputableInOWithOutput.lengthNat).of_enc_eq
      fun _ => rfl
  refine .mono (by fun_prop) 3 (fun x => ?_) fun x => ?_
  all_goals
    have hp : x.length + 1 ≤ (x.length + 1) ^ k := Nat.le_self_pow (by omega) _
    dsimp only [Function.comp_apply, id_eq, encBits_apply]
  · have hs : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ (k + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hl : x.length + 1 ≤ (x.length + 1) ^ (k + 1) := Nat.le_self_pow (by omega) _
    omega
  · omega

/-- **Unframing is linear**: the word framed at the start of a word is read in linear time and
space. -/
theorem ComputableInOWithOutput.undelimit :
    ComputableInOWithOutput Cslib.Encoding.undelimit encBits encBits (fun x => x.length)
      fun x => x.length := by
  fun_prop

/-- Testing whether a framed word has polynomially sufficient padding takes quadratic time and
linear space in the full input length, independently of the fixed exponent. -/
theorem computableInO_polynomialPaddingGuard (k : ℕ) :
    ComputableInOWithOutput
      (fun x : List Bool => decide (((undelimit x).length + 1) ^ k ≤ x.length))
      encBits encBool (fun x => (x.length + 1) ^ 2) (fun x => x.length + 1) := by
  have hp : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide ((p.1 + 1) ^ k ≤ p.2))
      (encProd encNat encNat) encBool :=
    ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.binary_pow' (by fun_prop) (.const k))
      (.snd encNat encNat)
  have hu := ComputableInOWithOutput.undelimit
  have h := hp.natPair_inO.comp
    ((ComputableInOWithOutput.lengthNat.comp hu).prod ComputableInOWithOutput.lengthNat)
  refine h.mono 12 (fun x => ?_) fun x => ?_
  all_goals
    have hu := length_undelimit_le x
    have h₁ := length_encNat_le_self (undelimit x).length
    have h₂ := length_encNat_le_self x.length
    dsimp only [Function.comp_apply, encBits_apply]
  · have hs := Nat.pow_le_pow_left (Nat.add_le_add_right hu 1) 2
    nlinarith
  · omega

end Turing.MultiTapeTM
