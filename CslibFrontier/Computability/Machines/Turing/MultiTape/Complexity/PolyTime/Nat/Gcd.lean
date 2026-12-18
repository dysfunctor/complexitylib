/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial-time greatest common divisor and modular inverse on binary naturals

Euclid's algorithm on the binary encoding `Turing.MultiTapeTM.encNat`. Each step
`Turing.MultiTapeTM.BinaryGcd.gcdStep` replaces `(a, b)` by `(b, a % b)` when `b ≠ 0` and fixes
`(a, 0)`. After the first step the state satisfies `b ≤ a`, and every subsequent step with `0 < b`
at least halves the product `a * b` (`BinaryGcd.gcd_product_halving`). Because
`a * b < 2 ^ (a.size + b.size)`, iterating `gcdStep` for
`BinaryGcd.gcdCount (a, b) = a.bits.length + b.bits.length + 1` steps reaches `(Nat.gcd a b, 0)`
(`BinaryGcd.iterate_gcdStep_eq`). At every intermediate step both components are at most
`max a b`, so the encoded pair length never exceeds a linear bound in the input length.

Tracking the unsigned Bézout coefficients modulo `m` alongside `(r₀, r₁)` yields the polynomial-time
modular inverse `Turing.MultiTapeTM.BinaryGcd.modInv`: each step `BinaryGcd.modInvStep m` updates
`(t₀, t₁)` in `{0, …, m - 1}` so that `a * t₀ ≡ r₀ [MOD m]` and `a * t₁ ≡ r₁ [MOD m]`. After
`gcdCount (m, a)` steps, `a * modInv a m ≡ Nat.gcd m a [MOD m]`, giving `a * modInv a m ≡ 1 [MOD m]`
whenever `Nat.Coprime a m`.

## Main definitions

* `Turing.MultiTapeTM.BinaryGcd.gcdStep`: one Euclidean remainder step on `ℕ × ℕ`.
* `Turing.MultiTapeTM.BinaryGcd.gcdCount`: the fuel `a.bits.length + b.bits.length + 1` sufficient
  to reach a zero remainder.
* `Turing.MultiTapeTM.BinaryGcd.ModInvState`: state `⟨rem0, rem1, coeff0, coeff1⟩` of the
  extended-Euclidean modular-inverse loop.
* `Turing.MultiTapeTM.BinaryGcd.modInv`: unsigned extended-Euclidean modular inverse modulo `m`.

## Main results

* `Turing.MultiTapeTM.BinaryGcd.gcd_product_halving`: when `0 < a ≤ b`, `2 * (a * (b % a)) ≤ a * b`.
* `Turing.MultiTapeTM.BinaryGcd.iterate_gcdStep_eq`: iterating `gcdStep` for `gcdCount p` steps
  produces `(Nat.gcd p.1 p.2, 0)`.
* `Turing.MultiTapeTM.BinaryGcd.mul_modInv_modEq_gcd`,
  `Turing.MultiTapeTM.BinaryGcd.mul_modInv_modEq_one`, `Turing.MultiTapeTM.BinaryGcd.modInv_lt`,
  `Turing.MultiTapeTM.BinaryGcd.modInv_eq_zmod_inv_val`,
  `Turing.MultiTapeTM.BinaryGcd.natCast_modInv_eq_inv`,
  `Turing.MultiTapeTM.BinaryGcd.natCast_modInv_eq_inv_of_prime`:
  correctness, range bounds, and `ZMod` inverse bridge for `BinaryGcd.modInv`.
* `Turing.MultiTapeTM.ComputableInPolyTime.binary_gcd`, `.binary_gcd'`,
  `Turing.MultiTapeTM.ComputableInPolyTime.binary_lcm`, `.binary_lcm'`,
  `Turing.MultiTapeTM.ComputableInPolyTime.binary_modInv`, `.binary_modInv'`: polynomial-time
  certificates for `Nat.gcd`, `Nat.lcm`, and `BinaryGcd.modInv` on `encNat`.

## References

* `gcd_product_halving` is adapted from OpenAI's formalization [OpenAI2026RationalHitting] at
  revision adc7f1241b42e322a6451854ab7e4b4c146bf78a (file
  lean/OAI/Computability/RationalHitting/BinaryFactorial.lean), via the complexitylib port
  [Schlesinger2026RationalHitting] at revision add0aca8ee0d71e68969f2cb45cf91554a50f787.
-/

@[expose] public section

namespace Turing.MultiTapeTM.BinaryGcd

/-- Euclid's product is halved at every ordered step. -/
theorem gcd_product_halving {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    2 * (a * (b % a)) ≤ a * b := by
  have hr := Nat.mod_lt b ha
  have hid := Nat.mod_add_div b a
  have hmul := Nat.mul_le_mul_left a ((Nat.one_le_div_iff ha).mpr hab)
  nlinarith

/-- One step of Euclid's algorithm: replace `(a, b)` by `(b, a % b)` while `b ≠ 0`. -/
def gcdStep (state : ℕ × ℕ) : ℕ × ℕ :=
  if state.2 = 0 then state else (state.2, state.1 % state.2)

/-- Number of Euclidean steps sufficient to reduce `(p.1, p.2)` to `(Nat.gcd p.1 p.2, 0)`. -/
def gcdCount (p : ℕ × ℕ) : ℕ :=
  p.1.bits.length + p.2.bits.length + 1

lemma gcd_gcdStep (s : ℕ × ℕ) : Nat.gcd (gcdStep s).1 (gcdStep s).2 = Nat.gcd s.1 s.2 := by
  unfold gcdStep
  split_ifs with h
  · rfl
  · calc Nat.gcd s.2 (s.1 % s.2)
        = Nat.gcd (s.1 % s.2) s.2 := Nat.gcd_comm _ _
      _ = Nat.gcd s.2 s.1 := (Nat.gcd_rec s.2 s.1).symm
      _ = Nat.gcd s.1 s.2 := Nat.gcd_comm _ _

lemma gcd_iterate_gcdStep (s : ℕ × ℕ) (i : ℕ) :
    Nat.gcd (gcdStep^[i] s).1 (gcdStep^[i] s).2 = Nat.gcd s.1 s.2 := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih, gcd_gcdStep]

lemma max_gcdStep_le (s : ℕ × ℕ) : max (gcdStep s).1 (gcdStep s).2 ≤ max s.1 s.2 := by
  unfold gcdStep
  split_ifs with h
  · exact le_rfl
  · exact max_le (le_max_right s.1 s.2) ((Nat.mod_le s.1 s.2).trans (le_max_left s.1 s.2))

lemma max_iterate_gcdStep_le (s : ℕ × ℕ) (i : ℕ) :
    max (gcdStep^[i] s).1 (gcdStep^[i] s).2 ≤ max s.1 s.2 := by
  induction i generalizing s with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (gcdStep s)).trans (max_gcdStep_le s)

lemma snd_gcdStep_le_fst (s : ℕ × ℕ) : (gcdStep s).2 ≤ (gcdStep s).1 := by
  unfold gcdStep
  split_ifs with h
  · lia
  · exact (Nat.mod_lt s.1 (Nat.pos_of_ne_zero h)).le

lemma mul_gcdStep_le (s : ℕ × ℕ) : (gcdStep s).1 * (gcdStep s).2 ≤ s.1 * s.2 := by
  unfold gcdStep
  split_ifs with h
  · exact le_rfl
  · rw [Nat.mul_comm s.1 s.2]
    exact Nat.mul_le_mul_left s.2 (Nat.mod_le s.1 s.2)

lemma mul_gcdStep_two_le (s : ℕ × ℕ) (hs : s.2 ≤ s.1) :
    2 * ((gcdStep s).1 * (gcdStep s).2) ≤ s.1 * s.2 := by
  unfold gcdStep
  split_ifs with h
  · simp [h]
  · calc 2 * (s.2 * (s.1 % s.2))
        ≤ s.2 * s.1 := gcd_product_halving (Nat.pos_of_ne_zero h) hs
      _ = s.1 * s.2 := Nat.mul_comm s.2 s.1

lemma iterate_gcdStep_product_le (s : ℕ × ℕ) (hs : s.2 ≤ s.1) (k : ℕ) :
    (gcdStep^[k] s).2 ≤ (gcdStep^[k] s).1 ∧
      2 ^ k * ((gcdStep^[k] s).1 * (gcdStep^[k] s).2) ≤ s.1 * s.2 := by
  induction k generalizing s with
  | zero => simp [hs]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hord, hprod⟩ := ih (gcdStep s) (snd_gcdStep_le_fst s)
    refine ⟨hord, ?_⟩
    calc 2 ^ (k + 1) * ((gcdStep^[k] (gcdStep s)).1 * (gcdStep^[k] (gcdStep s)).2)
        = 2 * (2 ^ k * ((gcdStep^[k] (gcdStep s)).1 * (gcdStep^[k] (gcdStep s)).2)) := by ring
      _ ≤ 2 * ((gcdStep s).1 * (gcdStep s).2) := Nat.mul_le_mul_left 2 hprod
      _ ≤ s.1 * s.2 := mul_gcdStep_two_le s hs

lemma snd_iterate_gcdStep_gcdCount (p : ℕ × ℕ) :
    (gcdStep^[gcdCount p] p).2 = 0 := by
  unfold gcdCount
  rw [Function.iterate_add_apply, Function.iterate_one]
  set k := p.1.bits.length + p.2.bits.length
  obtain ⟨hord, hprod⟩ := iterate_gcdStep_product_le (gcdStep p) (snd_gcdStep_le_fst p) k
  have h₁ : p.1 < 2 ^ p.1.bits.length := Nat.size_eq_bits_len p.1 ▸ Nat.lt_size_self p.1
  have h₂ : p.2 < 2 ^ p.2.bits.length := Nat.size_eq_bits_len p.2 ▸ Nat.lt_size_self p.2
  have hmul : (gcdStep p).1 * (gcdStep p).2 < 2 ^ k :=
    (mul_gcdStep_le p).trans_lt (Nat.pow_add 2 _ _ ▸ Nat.mul_lt_mul'' h₁ h₂)
  by_contra hne
  have hpos : 1 ≤ (gcdStep^[k] (gcdStep p)).1 * (gcdStep^[k] (gcdStep p)).2 :=
    Nat.mul_pos (lt_of_lt_of_le (Nat.pos_of_ne_zero hne) hord) (Nat.pos_of_ne_zero hne)
  nlinarith [Nat.le_mul_of_pos_right (2 ^ k) hpos]

/-- Iterating `gcdStep` for `gcdCount p` steps reaches `(Nat.gcd p.1 p.2, 0)`. -/
theorem iterate_gcdStep_eq (p : ℕ × ℕ) :
    gcdStep^[gcdCount p] p = (Nat.gcd p.1 p.2, 0) := by
  have hsnd := snd_iterate_gcdStep_gcdCount p
  have hgcd := gcd_iterate_gcdStep p (gcdCount p)
  rw [hsnd, Nat.gcd_zero_right] at hgcd
  exact Prod.ext hgcd hsnd

/-- At every Euclidean step, the encoded pair has length at most
`3 * (encProd encNat encNat p).length`. -/
theorem length_encProd_iterate_gcdStep_le (p : ℕ × ℕ) (i : ℕ) :
    (encProd encNat encNat (gcdStep^[i] p)).length ≤ 3 * (encProd encNat encNat p).length := by
  have hmax := max_iterate_gcdStep_le p i
  have hs₁ := Nat.size_le_size ((le_max_left _ _).trans hmax)
  have hs₂ := Nat.size_le_size ((le_max_right _ _).trans hmax)
  have hm : (max p.1 p.2).size ≤ p.1.size + p.2.size := by grind
  simp only [length_encProd, encNat_apply, Nat.size_eq_bits_len] at hs₁ hs₂ hm ⊢
  lia

/-- State of the unsigned extended-Euclidean modular-inverse loop modulo `m`: current remainders
`rem0, rem1` and unsigned Bézout coefficients `coeff0, coeff1` tracking
`a * coeff0 ≡ rem0 [MOD m]` and `a * coeff1 ≡ rem1 [MOD m]`. -/
@[ext]
structure ModInvState where
  /-- Current leading remainder `r₀`. -/
  rem0 : ℕ
  /-- Current active remainder `r₁`; the loop fixes states with `rem1 = 0`. -/
  rem1 : ℕ
  /-- Unsigned Bézout coefficient `t₀` paired with `rem0`. -/
  coeff0 : ℕ
  /-- Unsigned Bézout coefficient `t₁` paired with `rem1`. -/
  coeff1 : ℕ
  deriving DecidableEq, Inhabited

/-- Initial state `⟨m, a, 0, if m ≤ 1 then 0 else 1⟩` for the unsigned extended-Euclidean
modular-inverse loop. -/
def modInvInit (a m : ℕ) : ModInvState :=
  ⟨m, a, 0, if m ≤ 1 then 0 else 1⟩

/-- Next unsigned Bézout coefficient `(t₀ + m - (q * t₁) % m) % m` modulo `m`. -/
def modInvNext (m q t₀ t₁ : ℕ) : ℕ :=
  (t₀ + m - (q * t₁) % m) % m

/-- One step of the unsigned extended-Euclidean loop modulo `m`: advance the remainder pair
`(rem0, rem1)` by `gcdStep` and update `(coeff0, coeff1)` to
`(coeff1, modInvNext m (rem0 / rem1) coeff0 coeff1)` while `rem1 ≠ 0`. -/
def modInvStep (m : ℕ) (s : ModInvState) : ModInvState :=
  if s.rem1 = 0 then s
  else ⟨s.rem1, s.rem0 % s.rem1, s.coeff1, modInvNext m (s.rem0 / s.rem1) s.coeff0 s.coeff1⟩

/-- Unsigned modular inverse of `a` modulo `m`, computed by the extended Euclidean algorithm.
When `0 < m`, `a * modInv a m ≡ Nat.gcd m a [MOD m]` and `modInv a m < m`; when
`Nat.Coprime a m`, `a * modInv a m ≡ 1 [MOD m]`. -/
def modInv (a m : ℕ) : ℕ :=
  ((modInvStep m)^[gcdCount (m, a)] (modInvInit a m)).coeff0

private lemma remPair_modInvStep (m : ℕ) (s : ModInvState) :
    ((modInvStep m s).rem0, (modInvStep m s).rem1) = gcdStep (s.rem0, s.rem1) := by
  dsimp only [modInvStep, gcdStep]
  split_ifs <;> rfl

private lemma remPair_iterate_modInvStep (a m i : ℕ) :
    (((modInvStep m)^[i] (modInvInit a m)).rem0,
      ((modInvStep m)^[i] (modInvInit a m)).rem1) = gcdStep^[i] (m, a) :=
  (show Function.Semiconj (fun q : ModInvState => (q.rem0, q.rem1)) (modInvStep m) gcdStep from
    remPair_modInvStep m).iterate_right i (modInvInit a m)

private lemma coeff_modInvStep_le (m : ℕ) (s : ModInvState)
    (h₁ : s.coeff0 ≤ m) (h₂ : s.coeff1 ≤ m) :
    (modInvStep m s).coeff0 ≤ m ∧ (modInvStep m s).coeff1 ≤ m := by
  dsimp only [modInvStep, modInvNext]
  split_ifs with hr
  · exact ⟨h₁, h₂⟩
  · refine ⟨h₂, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Nat.le_zero.mp h₁, Nat.le_zero.mp h₂]
    · exact (Nat.mod_lt _ hm).le

private lemma coeff_iterate_modInvStep_le (a m i : ℕ) :
    ((modInvStep m)^[i] (modInvInit a m)).coeff0 ≤ m ∧
      ((modInvStep m)^[i] (modInvInit a m)).coeff1 ≤ m := by
  refine Set.MapsTo.iterate (s := {q : ModInvState | q.coeff0 ≤ m ∧ q.coeff1 ≤ m})
    (fun q ⟨h₁, h₂⟩ => coeff_modInvStep_le m q h₁ h₂) i ⟨Nat.zero_le m, ?_⟩
  dsimp only [modInvInit]
  split_ifs <;> lia

private lemma coeff_modInvStep_lt {m : ℕ} (hm : 0 < m) (s : ModInvState)
    (h₁ : s.coeff0 < m) (h₂ : s.coeff1 < m) :
    (modInvStep m s).coeff0 < m ∧ (modInvStep m s).coeff1 < m := by
  dsimp only [modInvStep, modInvNext]
  split_ifs with hr
  · exact ⟨h₁, h₂⟩
  · exact ⟨h₂, Nat.mod_lt _ hm⟩

/-- When `0 < m`, `modInv a m < m`. -/
theorem modInv_lt {a m : ℕ} (hm : 0 < m) : modInv a m < m := by
  refine (Set.MapsTo.iterate (s := {q : ModInvState | q.coeff0 < m ∧ q.coeff1 < m})
    (fun q ⟨h₁, h₂⟩ => coeff_modInvStep_lt hm q h₁ h₂) (gcdCount (m, a)) ⟨hm, ?_⟩).1
  dsimp only [modInvInit]
  split_ifs <;> lia

/-- For every `a` and `m`, `modInv a m ≤ m`. -/
theorem modInv_le (a m : ℕ) : modInv a m ≤ m :=
  (coeff_iterate_modInvStep_le a m (gcdCount (m, a))).1

private lemma modEq_modInvStep {a m : ℕ} (hm : 0 < m) (s : ModInvState)
    (hm₁ : a * s.coeff0 ≡ s.rem0 [MOD m]) (hm₂ : a * s.coeff1 ≡ s.rem1 [MOD m]) :
    a * (modInvStep m s).coeff0 ≡ (modInvStep m s).rem0 [MOD m] ∧
      a * (modInvStep m s).coeff1 ≡ (modInvStep m s).rem1 [MOD m] := by
  dsimp only [modInvStep, modInvNext]
  split_ifs with hr
  · exact ⟨hm₁, hm₂⟩
  · refine ⟨hm₂, (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_⟩
    have hu : s.rem0 / s.rem1 * s.coeff1 % m ≤ s.coeff0 + m := (Nat.mod_lt _ hm).le.trans (by lia)
    have hd := congrArg (Nat.cast : ℕ → ZMod m) (Nat.mod_add_div s.rem0 s.rem1)
    rw [← ZMod.natCast_eq_natCast_iff] at hm₁ hm₂
    push_cast [ZMod.natCast_mod, Nat.cast_sub hu, ZMod.natCast_self] at hm₁ hm₂ hd ⊢
    linear_combination hm₁ - ((s.rem0 / s.rem1 : ℕ) : ZMod m) * hm₂ - hd

/-- Extended Euclidean correctness modulo `m`: `a * modInv a m ≡ Nat.gcd m a [MOD m]`. -/
theorem mul_modInv_modEq_gcd (a : ℕ) {m : ℕ} (hm : 0 < m) :
    a * modInv a m ≡ Nat.gcd m a [MOD m] := by
  have hstep := Set.MapsTo.iterate
    (s := {q : ModInvState | a * q.coeff0 ≡ q.rem0 [MOD m] ∧ a * q.coeff1 ≡ q.rem1 [MOD m]})
    (fun q ⟨h₁, h₂⟩ => modEq_modInvStep hm q h₁ h₂) (gcdCount (m, a)) (x := modInvInit a m)
    ⟨by simp [modInvInit, Nat.ModEq], by
      dsimp only [modInvInit]
      split_ifs with hle
      · exact (show m = 1 by lia) ▸ Nat.modEq_one
      · rw [Nat.mul_one]⟩
  have hrem0 : ((modInvStep m)^[gcdCount (m, a)] (modInvInit a m)).rem0 = Nat.gcd m a :=
    congrArg Prod.fst ((remPair_iterate_modInvStep a m (gcdCount (m, a))).trans
      (iterate_gcdStep_eq (m, a)))
  simpa only [modInv, hrem0] using hstep.1

/-- Modular inverse correctness: when `Nat.Coprime a m`, `a * modInv a m ≡ 1 [MOD m]`. -/
theorem mul_modInv_modEq_one {a m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    a * modInv a m ≡ 1 [MOD m] := by
  simpa [Nat.gcd_comm, hcop.gcd_eq_one] using mul_modInv_modEq_gcd a hm

/-- When `0 < m` and `Nat.Coprime a m`, `modInv a m` equals the canonical natural-number
representative `((a : ZMod m)⁻¹).val` of the modular inverse in `ZMod m`. -/
theorem modInv_eq_zmod_inv_val {a m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    modInv a m = ((a : ZMod m)⁻¹).val := by
  rcases m with _ | _ | m
  · exact absurd hm (Nat.lt_irrefl 0)
  · rw [Nat.lt_one_iff.mp (modInv_lt (a := a) zero_lt_one),
      Nat.lt_one_iff.mp (ZMod.val_lt ((a : ZMod 1)⁻¹))]
  · have : Fact (1 < m + 2) := ⟨by lia⟩
    have hmul : (a : ZMod (m + 2)) * (modInv a (m + 2) : ZMod (m + 2)) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff (a * modInv a (m + 2)) 1 (m + 2)).mpr
        (mul_modInv_modEq_one (by lia) hcop)
    rw [ZMod.inv_eq_of_mul_eq_one (m + 2) _ _ hmul, ZMod.val_natCast_of_lt (modInv_lt (by lia))]

/-- When `0 < m` and `Nat.Coprime a m`, `modInv a m` casts to `(a : ZMod m)⁻¹` in `ZMod m`. -/
theorem natCast_modInv_eq_inv {a m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    ((modInv a m : ℕ) : ZMod m) = (a : ZMod m)⁻¹ := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [modInv_eq_zmod_inv_val hm hcop, ZMod.natCast_zmod_val]

/-- For prime `q` and `1 ≤ a < q`, `modInv a q` casts to `(a : ZMod q)⁻¹` in `ZMod q`. -/
theorem natCast_modInv_eq_inv_of_prime {a q : ℕ} (hq : q.Prime) (ha1 : 1 ≤ a) (hlt : a < q) :
    ((modInv a q : ℕ) : ZMod q) = (a : ZMod q)⁻¹ :=
  natCast_modInv_eq_inv hq.pos
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha1 hlt)).symm

attribute [irreducible] modInv

end Turing.MultiTapeTM.BinaryGcd

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Framed binary encoding of `BinaryGcd.ModInvState`: `rem0`, `rem1`, and `coeff0` each framed
(`encNat`), followed by `coeff1` (`encNat`). -/
private enc_structure encModInvState : BinaryGcd.ModInvState where
  rem0 : encNat, rem1 : encNat, coeff0 : encNat, coeff1 : encNat

/-- Iterate the binary Euclidean step a supplied unary number of times. -/
theorem binary_gcdIterate :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => BinaryGcd.gcdStep^[x.2] x.1)
      (encProd (encProd encNat encNat) encUnary) (encProd encNat encNat) := by
  exact iterate (snd _ _) (fst _ _) (by polytime [BinaryGcd.gcdStep])
    ((PolyBounded.const 3).mul .self)
    fun x j _ => (BinaryGcd.length_encProd_iterate_gcdStep_le x.1 j).trans
      (Nat.mul_le_mul_left 3 (length_le_encProd_left (encProd encNat encNat) encUnary x))

/-- Greatest common divisor of binary naturals via Euclid's algorithm. -/
@[fun_prop, program_certificate]
theorem binary_gcd : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.gcd p.1 p.2)
    (encProd encNat encNat) encNat := by
  have hcount : ComputableInPolyTime BinaryGcd.gcdCount
      (encProd encNat encNat) encUnary := by
    unfold BinaryGcd.gcdCount
    fun_prop
  simpa only [Function.comp_apply, BinaryGcd.iterate_gcdStep_eq] using
    (binary_gcdIterate.comp ((id' (encIn := encProd encNat encNat)).prod hcount)).fst'

/-- Greatest common divisor of computed binary values, fixing their intermediate encodings for
proof search. -/
@[fun_prop, program_certificate]
theorem binary_gcd' {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encNat)
    (hright : ComputableInPolyTime right input encNat) :
    ComputableInPolyTime (fun a => Nat.gcd (left a) (right a)) input encNat :=
  binary_gcd.comp (hleft.prod hright)

/-- At every extended-Euclidean step, the encoded state has length at most
`7 * (encProd encNat encNat (a, m)).length`. -/
private theorem length_encModInvState_iterate_modInvStep_le (a m i : ℕ) :
    (encModInvState ((BinaryGcd.modInvStep m)^[i] (BinaryGcd.modInvInit a m))).length ≤
      7 * (encProd encNat encNat (a, m)).length := by
  have hmax := BinaryGcd.max_iterate_gcdStep_le (m, a) i
  rw [← BinaryGcd.remPair_iterate_modInvStep a m i] at hmax
  have hsr₁ := Nat.size_le_size ((le_max_left _ _).trans hmax)
  have hsr₂ := Nat.size_le_size ((le_max_right _ _).trans hmax)
  have hm : (max m a).size ≤ m.size + a.size := by grind
  have hst₁ := Nat.size_le_size (BinaryGcd.coeff_iterate_modInvStep_le a m i).1
  have hst₂ := Nat.size_le_size (BinaryGcd.coeff_iterate_modInvStep_le a m i).2
  simp only [encModInvState_apply, encModInvStateFields, length_encProd, encNat_apply,
    Nat.size_eq_bits_len] at hsr₁ hsr₂ hm hst₁ hst₂ ⊢
  lia

/-- Unsigned modular inverse of binary naturals via the extended Euclidean algorithm. -/
@[fun_prop, program_certificate]
theorem binary_modInv : ComputableInPolyTime (fun p : ℕ × ℕ => BinaryGcd.modInv p.1 p.2)
    (encProd encNat encNat) encNat := by
  unfold BinaryGcd.modInv
  refine encModInvState_coeff0_polyTime <| iterateWith (snd encNat encNat)
    (by polytime [BinaryGcd.gcdCount]) (by polytime [BinaryGcd.modInvInit]) ?_
    (bound := fun p => 7 * (encProd encNat encNat p).length) ((PolyBounded.const 7).mul .self)
    fun p i _ => length_encModInvState_iterate_modInvStep_le p.1 p.2 i
  unfold BinaryGcd.modInvStep BinaryGcd.modInvNext
  exact ite_decide (by polytime) (snd _ _) (encModInvState_mk_polyTime
    (by fun_prop) (by polytime) (by fun_prop) (by polytime))

/-- Unsigned modular inverse of computed binary values, fixing their intermediate encodings for
proof search. -/
@[fun_prop, program_certificate]
theorem binary_modInv' {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encNat)
    (hright : ComputableInPolyTime right input encNat) :
    ComputableInPolyTime (fun a => BinaryGcd.modInv (left a) (right a)) input encNat :=
  binary_modInv.comp (hleft.prod hright)

/-- Least common multiple `Nat.lcm` of binary naturals, computed as `a * b / Nat.gcd a b`. -/
@[fun_prop, program_certificate]
theorem binary_lcm :
    ComputableInPolyTime (fun p : ℕ × ℕ => Nat.lcm p.1 p.2) (encProd encNat encNat) encNat :=
  binary_div' (binary_mul' (fst _ _) (snd _ _)) (binary_gcd' (fst _ _) (snd _ _))

/-- Least common multiple of computed binary naturals. -/
@[fun_prop, program_certificate]
theorem binary_lcm' {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encNat)
    (hright : ComputableInPolyTime right input encNat) :
    ComputableInPolyTime (fun a => Nat.lcm (left a) (right a)) input encNat :=
  binary_lcm.comp (hleft.prod hright)

end Turing.MultiTapeTM.ComputableInPolyTime

