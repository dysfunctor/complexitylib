/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistText

/-!
# Decimal expansion printing and value round-trip

Formats rational values whose denominator divides a power of ten as integer or `e-k` decimal
literals (`Cslib.Electrical.Text.printValue`) and proves that `Cslib.Electrical.Text.value?` reads
them back (`Cslib.Electrical.Text.value?_printValue`).

## Main definitions

* `Cslib.Electrical.Text.decExp`, `Cslib.Electrical.Text.printValue`,
  `Cslib.Electrical.Text.isDecimal`.

## Main statements

* `Cslib.Electrical.Text.decExp_dvd`, `Cslib.Electrical.Text.decExp_le`,
  `Cslib.Electrical.Text.decExp_eq_none_iff`.
* `Cslib.Electrical.Text.value?_printValue`: values with a decimal expansion are read back.
-/

public section

namespace Cslib.Electrical.Text

/-- The least exponent `k` with `d ∣ 10 ^ k`, and `none` if there is none (for `d = 0`, or if `d`
has a prime factor other than `2` and `5`); see `decExp_dvd`, `decExp_le` and
`decExp_eq_none_iff`. Mathlib's `Nat.maxPowDvdDiv` writes `d = 2ᵃ m` with `m` odd and
`m = 5ᵇ r` with `5 ∤ r`, and the exponent is `max a b` if `r = 1`. Each call of
`Nat.maxPowDvdDiv p n` squares the divisor at each step, so for `pᵉ` the largest power of `p`
dividing `n ≠ 0` it makes at most `Nat.log2 e + 2` steps, each with at most two remainders, one
product and one division of natural numbers (each with its own bit cost) and an update of the
exponent. -/
@[expose] def decExp (d : ℕ) : Option ℕ :=
  match Nat.maxPowDvdDiv 2 d with
  | (a, m) =>
    match Nat.maxPowDvdDiv 5 m with
    | (b, r) => if r = 1 then some (max a b) else none

/-- **The text of a value** whose denominator divides a power of ten: the integer `q 10ᵏ`
followed by `e-k`, or just the integer for an integer `q`. -/
@[expose] def printValue (q : ℚ) : List Char :=
  if q.den = 1 then Int.toDecimal q.num else
    match decExp q.den with
    | some k => Int.toDecimal (q.num * ((10 ^ k / q.den : ℕ) : ℤ)) ++ ['e', '-'] ++
        Nat.toDecimal k
    | none => []

/-- Whether a value has a decimal expansion that `printValue` writes. -/
@[expose] def isDecimal (q : ℚ) : Bool := q.den == 1 || (decExp q.den).isSome

section RoundTrip

/-! ### Values -/

private theorem digits_append :
    ∀ {l : List Char}, (∀ c ∈ l, c.isDigit = true) → ∀ {r : List Char},
      (∀ c ∈ r.head?, c.isDigit = false) → digits (l ++ r) = (l, r)
  | [], _, [], _ => rfl
  | [], _, c :: r, hr => by simp [digits, hr c rfl]
  | x :: l, hl, r, hr => by
    rw [List.cons_append, digits, ite_eq_left (hl x List.mem_cons_self),
      digits_append (fun c hc => hl c (List.mem_cons_of_mem _ hc)) hr]

private theorem fraction_cons {c : Char} (hc : c ≠ '.') (cs : List Char) :
    fraction (c :: cs) = ([], c :: cs) := by
  unfold fraction
  split
  · rename_i h; cases h; exact absurd rfl hc
  · rfl

private theorem digitsVal_nil : digitsVal [] = 0 := rfl

private theorem digitsVal_toDecimal (n : ℕ) : digitsVal (Nat.toDecimal n) = n := by
  have := (Nat.ofDecimal?_eq_some_iff.1 (Nat.ofDecimal?_toDecimal n)).2.2
  rwa [digitsVal, Nat.foldl_digitStep_eq_ofDigitChars]

private theorem sign_of_isDigit {d : Char} (hd : d.isDigit = true) (cs : List Char) :
    sign (d :: cs) = (false, d :: cs) := by
  unfold sign
  split
  · rename_i h; cases h; simp at hd
  · rename_i h; cases h; simp at hd
  · rfl

private theorem toDecimal_digits (n : ℕ) (r : List Char) (hr : ∀ c ∈ r.head?, c.isDigit = false) :
    digits (Nat.toDecimal n ++ r) = (Nat.toDecimal n, r) :=
  digits_append (fun _ hc => Nat.isDigit_of_mem_toDecimal hc) hr

/-- The sign and the digits of `Int.toDecimal a`. -/
private theorem sign_intToDecimal (a : ℤ) (r : List Char) :
    sign (Int.toDecimal a ++ r) = (decide (a < 0), Nat.toDecimal a.natAbs ++ r) := by
  unfold Int.toDecimal
  split_ifs with h
  · simp [sign, h]
  · obtain ⟨d, ds, he, hd⟩ := Nat.exists_toDecimal_eq_cons a.natAbs
    rw [he, List.cons_append, sign_of_isDigit hd]
    simp [h]

private theorem intCast_natAbs_sign (a : ℤ) :
    ((if decide (a < 0) = true then -1 else 1) * ((a.natAbs : ℕ) : ℚ)) = (a : ℚ) := by
  by_cases h : a < 0
  · simp only [h, decide_true, ↓reduceIte, neg_mul, one_mul]
    have : (a.natAbs : ℤ) = -a := by omega
    rw [← Int.cast_natCast, this, Int.cast_neg, neg_neg]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
    have : (a.natAbs : ℤ) = a := by omega
    rw [← Int.cast_natCast, this]

private theorem value?_mantissa_ite (neg : Bool) (ip fp : List Char) (z : ℤ) :
    (if (digitsVal ip == 0 && digitsVal fp == 0) = true then some (0 : ℚ)
     else some ((if neg then -1 else 1) *
       (((digitsVal ip : ℚ) + (digitsVal fp : ℚ) / 10 ^ fp.length) * (10 : ℚ) ^ z))) =
    some ((if neg then -1 else 1) *
      (((digitsVal ip : ℚ) + (digitsVal fp : ℚ) / 10 ^ fp.length) * (10 : ℚ) ^ z)) := by
  cases hz : digitsVal ip == 0 && digitsVal fp == 0
  · rfl
  · simp only [Bool.and_eq_true, beq_iff_eq] at hz
    simp only [↓reduceIte, hz.1, hz.2, Nat.cast_zero, zero_div, add_zero, zero_mul, mul_zero]

private theorem value?_intToDecimal (a : ℤ) : value? (Int.toDecimal a) = some (a : ℚ) := by
  have h := sign_intToDecimal a []
  rw [List.append_nil] at h
  have hd : digits (Nat.toDecimal a.natAbs) = (Nat.toDecimal a.natAbs, []) := by
    simpa only [List.append_nil] using toDecimal_digits a.natAbs [] (fun _ hc => nomatch hc)
  simp only [value?, h, List.append_nil, hd, fraction, exponent, lower, List.map_nil, suffixExp,
    List.isEmpty_iff, Nat.toDecimal_ne_nil, ↓reduceIte]
  rw [value?_mantissa_ite]
  simp only [digitsVal_toDecimal, digitsVal_nil, List.length_nil,
    pow_zero, Nat.cast_zero, zero_div, add_zero, zpow_zero, mul_one, intCast_natAbs_sign]

private theorem maxPowDvdDiv_spec {p n e q : ℕ} (hp : 1 < p) (hn : n ≠ 0)
    (h : Nat.maxPowDvdDiv p n = (e, q)) : q * p ^ e = n ∧ ¬p ∣ q := by
  have h1 := Nat.divMaxPow_mul_pow_padicValNat p n
  have h2 := Nat.not_dvd_divMaxPow hp hn
  unfold Nat.divMaxPow padicValNat at h1
  unfold Nat.divMaxPow at h2
  rw [h] at h1 h2
  exact ⟨h1, h2⟩

private theorem dvd_ten_pow_iff {d a m b r j : ℕ} (hm : m * 2 ^ a = d) (h2 : ¬2 ∣ m)
    (hr : r * 5 ^ b = m) (h5 : ¬5 ∣ r) : d ∣ 10 ^ j ↔ a ≤ j ∧ b ≤ j ∧ r = 1 := by
  subst hm hr
  have hten : 10 ^ j = 2 ^ j * 5 ^ j := by rw [← mul_pow]; norm_num
  rw [hten]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have hc : Nat.Coprime (2 ^ a) (5 ^ j) := Nat.Coprime.pow _ _ (by norm_num)
      exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1
        (hc.dvd_of_dvd_mul_right ((Dvd.intro_left _ rfl).trans h))
    · have hc : Nat.Coprime (5 ^ b) (2 ^ j) := Nat.Coprime.pow _ _ (by norm_num)
      exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1
        (hc.dvd_of_dvd_mul_left (((Dvd.intro_left r rfl).mul_right _).trans h))
    · have hr2 : Nat.Coprime r 2 := Nat.coprime_comm.1
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 fun h' => h2 (h'.mul_right _))
      have hr5 : Nat.Coprime r 5 := Nat.coprime_comm.1
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h5)
      exact Nat.Coprime.eq_one_of_dvd ((hr2.pow_right j).mul_right (hr5.pow_right j))
        (((dvd_mul_right r _).mul_right _).trans h)
  · rintro ⟨ha, hb, rfl⟩
    rw [one_mul, mul_comm]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 ha) (Nat.pow_dvd_pow 5 hb)

private theorem decExp_spec {d : ℕ} (hd : d ≠ 0) : ∃ a b r : ℕ,
    decExp d = (if r = 1 then some (max a b) else none) ∧
      ∀ j, d ∣ 10 ^ j ↔ a ≤ j ∧ b ≤ j ∧ r = 1 := by
  rcases h2 : Nat.maxPowDvdDiv 2 d with ⟨a, m⟩
  obtain ⟨hm, hm2⟩ := maxPowDvdDiv_spec (by norm_num) hd h2
  have hm0 : m ≠ 0 := by rintro rfl; exact hd (by simpa using hm.symm)
  rcases h5 : Nat.maxPowDvdDiv 5 m with ⟨b, r⟩
  obtain ⟨hr, hr5⟩ := maxPowDvdDiv_spec (by norm_num) hm0 h5
  exact ⟨a, b, r, by simp only [decExp, h2, h5], fun j => dvd_ten_pow_iff hm hm2 hr hr5⟩

/-- `decExp d` is an exponent `k` with `d ∣ 10 ^ k`. -/
theorem decExp_dvd {d k : ℕ} (h : decExp d = some k) : d ∣ 10 ^ k := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [decExp] at h
  obtain ⟨a, b, r, he, hj⟩ := decExp_spec hd
  rw [he] at h
  split_ifs at h with hr
  cases h
  exact (hj _).2 ⟨le_max_left _ _, le_max_right _ _, hr⟩

/-- `decExp d` is the least exponent `k` with `d ∣ 10 ^ k`. -/
theorem decExp_le {d k j : ℕ} (h : decExp d = some k) (hj : d ∣ 10 ^ j) : k ≤ j := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [decExp] at h
  obtain ⟨a, b, r, he, hdj⟩ := decExp_spec hd
  rw [he] at h
  split_ifs at h with hr
  cases h
  obtain ⟨ha, hb, -⟩ := (hdj j).1 hj
  exact max_le ha hb

/-- `decExp d = none` exactly when `d` divides no power of ten. -/
theorem decExp_eq_none_iff {d : ℕ} : decExp d = none ↔ ∀ k, ¬d ∣ 10 ^ k := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [decExp]
  obtain ⟨a, b, r, he, hj⟩ := decExp_spec hd
  rw [he]
  simp only [hj]
  by_cases hr : r = 1
  · simp only [hr, ↓reduceIte, reduceCtorEq, false_iff, not_forall, not_not]
    exact ⟨max a b, le_max_left _ _, le_max_right _ _, trivial⟩
  · simp [hr]

/-- **Values are read back.** -/
theorem value?_printValue {q : ℚ} (hq : isDecimal q = true) : value? (printValue q) = some q := by
  unfold printValue
  split_ifs with h1
  · rw [value?_intToDecimal]
    exact congrArg some (Rat.intCast_num_of_den_eq_one h1)
  · have hk : ∃ k, decExp q.den = some k := by
      simp only [isDecimal, Bool.or_eq_true, beq_iff_eq, h1, false_or,
        Option.isSome_iff_exists] at hq
      exact hq
    obtain ⟨k, hk⟩ := hk
    rw [hk]
    dsimp only
    set m := q.num * ((10 ^ k / q.den : ℕ) : ℤ)
    rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append]
    have hd : digits (Nat.toDecimal m.natAbs ++ 'e' :: '-' :: Nat.toDecimal k) =
        (Nat.toDecimal m.natAbs, 'e' :: '-' :: Nat.toDecimal k) :=
      toDecimal_digits _ _ (by simp)
    have he : exponent ('e' :: '-' :: Nat.toDecimal k) = (-(k : ℤ), []) := by
      have h2 : digits (Nat.toDecimal k) = (Nat.toDecimal k, []) := by
        simpa using toDecimal_digits k [] (by simp)
      simp [exponent, sign, h2, Nat.toDecimal_ne_nil, digitsVal_toDecimal]
    simp only [value?, sign_intToDecimal, hd, fraction_cons (show 'e' ≠ '.' by decide), he,
      lower, List.map_nil, suffixExp, List.isEmpty_iff, Nat.toDecimal_ne_nil, ↓reduceIte]
    rw [value?_mantissa_ite]
    simp only [digitsVal_nil, List.length_nil, pow_zero, Nat.cast_zero, zero_div, add_zero,
      digitsVal_toDecimal]
    rw [← mul_assoc, intCast_natAbs_sign]
    obtain ⟨c, hc⟩ := decExp_dvd hk
    have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hc' : (10 ^ k / q.den : ℕ) = c := by
      rw [hc, Nat.mul_div_cancel_left _ q.den_pos]
    have hcq : ((10 : ℚ) ^ k) = q.den * c := by exact_mod_cast hc
    congr 1
    simp only [m, hc', Int.cast_mul, Int.cast_natCast, zpow_neg, zpow_natCast, hcq]
    have hc0 : (c : ℚ) ≠ 0 := by
      rintro h0; rw [h0, mul_zero] at hcq; exact pow_ne_zero k (by norm_num) hcq
    rw [mul_inv, ← mul_assoc]
    calc (q.num : ℚ) * c * (q.den : ℚ)⁻¹ * (c : ℚ)⁻¹ = q.num / q.den := by
          field_simp
      _ = q := Rat.num_div_den q

end RoundTrip

end Cslib.Electrical.Text
