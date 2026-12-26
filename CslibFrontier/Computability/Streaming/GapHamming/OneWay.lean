/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Computability.Streaming.GapHamming.IndexBound
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Nat.Choose.Central
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.Minimax.Counting
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jayram–Kumar–Sivakumar one-way Gap-Hamming Distance lower bound

This module defines the public-coin one-way `GHD_N` solver predicate
(`Cslib.Streaming.SolvesOneWayGapHamming`) and proves the `Ω(N)` communication lower bound of
Jayram, Kumar, and Sivakumar [JayramKumarSivakumar2008], decoupled from `Streaming.*`.

For odd `ℓ = 2 * r + 1`, Alice maps `x : BitString ℓ` and a shared uniform random vector
`R : BitString ℓ` to the sign bit of the `±1` inner product `⟨x, R⟩`, while Bob outputs `R i`.
Sign-flip symmetry on the `2 * r` coordinates `j ≠ i` yields exact mismatch probability
`1 / 2 - (±1) * C(2 r, r) / 2 ^ (2 * r + 1)`, with central-binomial bias bound
`(4 ^ r) ^ 2 ≤ (4 * r + 1) * C(2 r, r) ^ 2`. Repeating over `N` independent trials via Hoeffding's
inequality, Yao averaging, and `Cslib.Streaming.oneWay_index_lower_bound_exp` proves
`N ≤ 7056 * b + 21312` at gap `√N` and error `1 / 3`.

## Main definitions

* `Cslib.Streaming.SolvesOneWayGapHamming`: a public-coin one-way `(enc, dec)` solver for the
  `N`-bit Gap-Hamming Distance problem with gap `g` and error at most `δ`.

## Main results

* `Cslib.Streaming.oneWay_gapHamming_lower_bound`,
  `Cslib.Streaming.oneWay_gapHamming_lower_bound_one_third`: Jayram–Kumar–Sivakumar `Ω(N)`
  one-way lower bound for Gap-Hamming Distance (`N ≤ 7056 * b + 21312` at gap `√N`, error `1 / 3`).

## References

* [T. S. Jayram, R. Kumar, D. Sivakumar, *The One-Way Communication Complexity of Hamming
  Distance*][JayramKumarSivakumar2008]
-/

public section

namespace Cslib.Streaming

open Finset
open scoped BigOperators

/-- A public-coin one-way solver `μ` over `(enc, dec)` pairs solves the **`N`-bit Gap-Hamming
Distance problem** with gap `g` and error at most `δ` if it outputs `true` with probability at
least `1 - δ` whenever `hammingDist u v ≤ N / 2 - g`, and `false` with probability at least
`1 - δ` whenever `N / 2 + g ≤ hammingDist u v`. -/
@[expose] def SolvesOneWayGapHamming {N b : ℕ}
    (μ : PMF ((BitString N → BitString b) × (BitString b → BitString N → Bool)))
    (g δ : ℝ) : Prop :=
  (∀ u v : BitString N, (hammingDist u v : ℝ) ≤ (N : ℝ) / 2 - g →
    (μ.toOuterMeasure {p | p.2 (p.1 u) v ≠ true}).toReal ≤ δ) ∧
  (∀ u v : BitString N, (N : ℝ) / 2 + g ≤ (hammingDist u v : ℝ) →
    (μ.toOuterMeasure {p | p.2 (p.1 u) v ≠ false}).toReal ≤ δ)

/-- Alice's single-coordinate JKS bit: `true` iff `⟨x, R⟩ > 0`. -/
private def jksAliceBit {ℓ : ℕ} (x R : BitString ℓ) : Bool :=
  decide (0 < BitString.signInner x R)

/-- The contribution of coordinates `j ≠ i` to `⟨x, R⟩`, weighted by `±1` of `R i`. -/
private def jksRest {ℓ : ℕ} (x R : BitString ℓ) (i : Fin ℓ) : ℤ :=
  ∑ j ∈ univ.erase i, (if x j = R j then (1 : ℤ) else -1)

private def jksTwistedRest {ℓ : ℕ} (x : BitString ℓ) (i : Fin ℓ) (R : BitString ℓ) : ℤ :=
  (if R i then (1 : ℤ) else -1) * jksRest x R i

private theorem jksRest_eq_two_mul_sub {r : ℕ} (x R : BitString (2 * r + 1))
    (i : Fin (2 * r + 1)) :
    jksRest x R i = 2 * (#{j ∈ univ.erase i | x j = R j} : ℤ) - (2 * r : ℤ) := by
  have hcard : #(univ.erase i) = 2 * r := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  have hsplit : ∑ j ∈ univ.erase i, (if x j = R j then (1 : ℤ) else -1) =
      ∑ j ∈ univ.erase i, (if x j = R j then (2 : ℤ) else 0) -
        ∑ _j ∈ univ.erase i, (1 : ℤ) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [jksRest, hsplit, sum_ite, sum_const_zero, add_zero, sum_const, sum_const, hcard]
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem jksTwistedRest_even {r : ℕ} (x R : BitString (2 * r + 1)) (i : Fin (2 * r + 1)) :
    ∃ m : ℤ, jksTwistedRest x i R = 2 * m := by
  rw [jksTwistedRest, jksRest_eq_two_mul_sub]
  cases R i
  · exact ⟨r - #{j ∈ univ.erase i | x j = R j}, by
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring⟩
  · exact ⟨#{j ∈ univ.erase i | x j = R j} - r, by
      simp only [↓reduceIte]
      ring⟩

private theorem jksSignInner_mul_sign {r : ℕ} (x R : BitString (2 * r + 1))
    (i : Fin (2 * r + 1)) :
    (if R i then (1 : ℤ) else -1) * BitString.signInner x R =
      (if x i then (1 : ℤ) else -1) + jksTwistedRest x i R := by
  have hterm : ∀ j : Fin (2 * r + 1),
      (if x j then (1 : ℤ) else -1) * (if R j then 1 else -1) =
        if x j = R j then 1 else -1 := fun j => by
    cases x j <;> cases R j <;> rfl
  have hsplit : BitString.signInner x R =
      (if x i = R i then (1 : ℤ) else -1) + jksRest x R i := by
    rw [BitString.signInner, jksRest, ← add_sum_erase _ _ (mem_univ i)]
    congr 1
    · exact hterm i
    · exact sum_congr rfl fun j _ => hterm j
  rw [hsplit, mul_add, jksTwistedRest]
  congr 1
  cases x i <;> cases R i <;> rfl

private theorem jksAliceBit_ne_iff {r : ℕ} (x R : BitString (2 * r + 1)) (i : Fin (2 * r + 1)) :
    jksAliceBit x R ≠ R i ↔
      (if x i then jksTwistedRest x i R < 0 else jksTwistedRest x i R ≤ 0) := by
  obtain ⟨m, hm⟩ := jksTwistedRest_even x R i
  have hmul := jksSignInner_mul_sign x R i
  rw [hm] at hmul
  rw [jksAliceBit]
  cases hx : x i <;> cases hR : R i <;> simp only [hx, hR, Bool.false_eq_true, ↓reduceIte, ne_eq,
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt, hm, one_mul,
    neg_one_mul] at hmul ⊢ <;> omega

private theorem card_jksTwistedRest_eq_zero {r : ℕ} (x : BitString (2 * r + 1))
    (i : Fin (2 * r + 1)) :
    #{R : BitString (2 * r + 1) | jksTwistedRest x i R = 0} = 2 * (2 * r).choose r := by
  have hcard_erase : #(univ.erase i) = 2 * r := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  let T : Finset (Bool × Finset (Fin (2 * r + 1))) :=
    (univ : Finset Bool) ×ˢ powersetCard r (univ.erase i)
  have hbij : #T = #{R : BitString (2 * r + 1) | jksTwistedRest x i R = 0} := by
    refine card_bij
      (fun p _ => fun j => if j = i then p.1 else if j ∈ p.2 then x j else !x j) ?_ ?_ ?_
    · intro p hp
      simp only [T, mem_product, mem_univ, true_and, mem_powersetCard] at hp
      simp only [mem_filter, mem_univ, true_and, jksTwistedRest, jksRest_eq_two_mul_sub]
      have hf : (univ.erase i).filter
          (fun j => x j = if j = i then p.1 else if j ∈ p.2 then x j else !x j) = p.2 := by
        ext j
        simp only [mem_filter, mem_erase, mem_univ, and_true]
        constructor
        · rintro ⟨hji, hxj⟩
          simp only [hji, ↓reduceIte] at hxj
          by_cases hjp : j ∈ p.2
          · exact hjp
          · simp only [hjp, ↓reduceIte] at hxj
            cases hx : x j <;> simp_all
        · intro hjp
          have hji : j ≠ i := (mem_erase.1 (hp.1 hjp)).1
          refine ⟨hji, ?_⟩
          simp only [hji, hjp, ↓reduceIte]
      rw [hf, hp.2]
      simp
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [T, mem_product, mem_univ, true_and, mem_powersetCard] at hp₁ hp₂
      ext
      · have hi := congrFun h i
        simpa using hi
      · rename_i j
        by_cases hji : j = i
        · rw [hji]
          have h1 : i ∉ p₁.2 := fun h1 => (mem_erase.1 (hp₁.1 h1)).1 rfl
          have h2 : i ∉ p₂.2 := fun h2 => (mem_erase.1 (hp₂.1 h2)).1 rfl
          simp [h1, h2]
        · have hj := congrFun h j
          simp only [hji, ↓reduceIte] at hj
          by_cases h1 : j ∈ p₁.2 <;> by_cases h2 : j ∈ p₂.2 <;> simp_all
    · intro R hR
      simp only [mem_filter, mem_univ, true_and, jksTwistedRest, jksRest_eq_two_mul_sub] at hR
      have hcard_eq : #{j ∈ univ.erase i | x j = R j} = r := by
        cases hRi : R i <;>
          simp only [hRi, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at hR <;> omega
      refine ⟨(R i, (univ.erase i).filter fun j => x j = R j), ?_, ?_⟩
      · simp only [T, mem_product, mem_univ, true_and, mem_powersetCard]
        exact ⟨filter_subset _ _, hcard_eq⟩
      · funext j
        by_cases hji : j = i
        · simp [hji]
        · simp only [hji, ↓reduceIte, mem_filter, mem_erase, mem_univ, and_true, ne_eq,
            not_false_eq_true, true_and]
          cases x j <;> cases R j <;> simp
  rw [← hbij, card_product, card_univ, Fintype.card_bool, card_powersetCard, hcard_erase]

private theorem card_jksTwistedRest_lt_eq_gt {r : ℕ} (x : BitString (2 * r + 1))
    (i : Fin (2 * r + 1)) :
    #{R : BitString (2 * r + 1) | jksTwistedRest x i R < 0} =
      #{R : BitString (2 * r + 1) | 0 < jksTwistedRest x i R} := by
  let flip : BitString (2 * r + 1) → BitString (2 * r + 1) :=
    fun R j => if j = i then R j else !R j
  have hflip_rest : ∀ R, jksRest x (flip R) i = -jksRest x R i := by
    intro R
    rw [jksRest, jksRest, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := (mem_erase.1 hj).1
    simp only [flip, hji, ↓reduceIte]
    cases x j <;> cases R j <;> rfl
  have hflip_tw : ∀ R, jksTwistedRest x i (flip R) = -jksTwistedRest x i R := fun R => by
    simp only [jksTwistedRest, flip, ↓reduceIte, hflip_rest, mul_neg]
  have hflip_invol : ∀ R, flip (flip R) = R := fun R => by
    funext j
    simp only [flip]
    split_ifs <;> simp
  refine card_bij (fun R _ => flip R) ?_ ?_ ?_
  · intro R hR
    simp only [mem_filter, mem_univ, true_and] at hR ⊢
    rw [hflip_tw]
    omega
  · intro R₁ _ R₂ _ h
    have := congrArg flip h
    rwa [hflip_invol, hflip_invol] at this
  · intro R hR
    refine ⟨flip R, ?_, hflip_invol R⟩
    simp only [mem_filter, mem_univ, true_and] at hR ⊢
    rw [hflip_tw]
    omega

/-- **Exact JKS single-coordinate mismatch count**: for odd `ℓ = 2 * r + 1`, the number of
`R : BitString ℓ` with `jksAliceBit x R ≠ R i` is `4 ^ r - C(2 r, r)` if `x i = true` and
`4 ^ r + C(2 r, r)` if `x i = false`. -/
private theorem card_jksAliceBit_ne {r : ℕ} (x : BitString (2 * r + 1)) (i : Fin (2 * r + 1)) :
    #{R : BitString (2 * r + 1) | jksAliceBit x R ≠ R i} =
      if x i then 2 ^ (2 * r) - (2 * r).choose r else 2 ^ (2 * r) + (2 * r).choose r := by
  set L := univ.filter fun R : BitString (2 * r + 1) => jksTwistedRest x i R < 0
  set Z := univ.filter fun R : BitString (2 * r + 1) => jksTwistedRest x i R = 0
  set G := univ.filter fun R : BitString (2 * r + 1) => 0 < jksTwistedRest x i R
  have hZ : #Z = 2 * (2 * r).choose r := card_jksTwistedRest_eq_zero x i
  have hLG : #L = #G := card_jksTwistedRest_lt_eq_gt x i
  have htot : #L + #Z + #G = 2 ^ (2 * r + 1) := by
    have hLZ : Disjoint L Z := disjoint_filter.2 fun _ _ h1 h2 => by omega
    have hLZG : Disjoint (L ∪ Z) G := by
      rw [disjoint_union_left]
      exact ⟨disjoint_filter.2 fun _ _ h1 h2 => by omega,
        disjoint_filter.2 fun _ _ h1 h2 => by omega⟩
    have hunion : L ∪ Z ∪ G = univ := by
      ext R
      simp only [L, Z, G, mem_union, mem_filter, mem_univ, true_and, iff_true]
      omega
    rw [← card_union_of_disjoint hLZ, ← card_union_of_disjoint hLZG, hunion, card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hL : #L = 2 ^ (2 * r) - (2 * r).choose r := by
    have hpow : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by rw [pow_succ, mul_comm]
    omega
  cases hx : x i
  · have hfilter :
        (univ.filter fun R : BitString (2 * r + 1) => jksAliceBit x R ≠ R i) = L ∪ Z := by
      ext R
      simp only [L, Z, mem_union, mem_filter, mem_univ, true_and, jksAliceBit_ne_iff, hx,
        Bool.false_eq_true, ↓reduceIte]
      omega
    have hLZ : Disjoint L Z := disjoint_filter.2 fun _ _ h1 h2 => by omega
    rw [hfilter, card_union_of_disjoint hLZ, hL, hZ]
    have hle := Nat.choose_le_two_pow (2 * r) r
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · have hfilter : (univ.filter fun R : BitString (2 * r + 1) => jksAliceBit x R ≠ R i) = L := by
      ext R
      simp only [L, mem_filter, mem_univ, true_and, jksAliceBit_ne_iff, hx, ↓reduceIte]
    rw [hfilter, hL]
    simp

/-- Real lower bound on the JKS central-binomial bias `C(2 r, r) / 2 ^ (2 * r + 1)`. -/
private theorem jksBias_ge (r : ℕ) :
    1 / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) ≤
      ((2 * r).choose r : ℝ) / (2 ^ (2 * r + 1) : ℝ) := by
  have h2 : (4 * r + 1 : ℝ) ≤ 2 * (2 * r + 1 : ℝ) := by linarith
  have h1 : (4 ^ r : ℝ) ^ 2 ≤ (4 * r + 1 : ℝ) * ((2 * r).choose r : ℝ) ^ 2 := by
    have hcb := Nat.sixteen_pow_le_mul_centralBinom_sq r
    rw [Nat.centralBinom_eq_two_mul_choose, show (16 : ℕ) ^ r = (4 ^ r) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num] at hcb
    exact_mod_cast hcb
  have h3 : (2 ^ (2 * r + 1) : ℝ) ^ 2 ≤
      (2 * Real.sqrt (2 * (2 * r + 1 : ℝ)) * ((2 * r).choose r : ℝ)) ^ 2 := by
    have hsq : (Real.sqrt (2 * (2 * r + 1 : ℝ))) ^ 2 = 2 * (2 * r + 1 : ℝ) :=
      Real.sq_sqrt (by positivity)
    have h4 : (2 ^ (2 * r + 1) : ℝ) ^ 2 = 4 * (4 ^ r : ℝ) ^ 2 := by
      rw [pow_add, pow_mul]
      norm_num
      ring
    rw [h4, mul_pow, mul_pow, hsq]
    nlinarith [sq_nonneg ((2 * r).choose r : ℝ)]
  have h4 : (2 ^ (2 * r + 1) : ℝ) ≤
      2 * Real.sqrt (2 * (2 * r + 1 : ℝ)) * ((2 * r).choose r : ℝ) := by
    have hnn1 : (0 : ℝ) ≤ 2 ^ (2 * r + 1) := by positivity
    have hnn2 : (0 : ℝ) ≤ 2 * Real.sqrt (2 * (2 * r + 1 : ℝ)) * ((2 * r).choose r : ℝ) := by
      positivity
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Exact expected mismatch probability of a single JKS trial over a uniform `R : BitString ℓ`. -/
private theorem jks_single_expect {r : ℕ} (x : BitString (2 * r + 1)) (i : Fin (2 * r + 1)) :
    ∑ R : BitString (2 * r + 1),
        (Probability.PMF.uniformOfFintype (BitString (2 * r + 1)) R).toReal *
          (if jksAliceBit x R ≠ R i then (1 : ℝ) else 0) =
      if x i then 1 / 2 - ((2 * r).choose r : ℝ) / 2 ^ (2 * r + 1)
      else 1 / 2 + ((2 * r).choose r : ℝ) / 2 ^ (2 * r + 1) := by
  simp only [Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← mul_sum, sum_boole]
  ennreal_to_real
  rw [card_jksAliceBit_ne x i]
  have hle := Nat.choose_le_two_pow (2 * r) r
  have hpow : (2 ^ (2 * r + 1) : ℝ) = 2 * (2 ^ (2 * r) : ℝ) := by rw [pow_succ, mul_comm]
  cases x i <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [hpow]
    ring
  · rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [hpow]
    ring

/-- Hoeffding concentration for the `N`-coordinate JKS reduction: for every `(x, i)`, the
probability that `hammingDist u v` fails to land in the intended `GHD_N` regime is at most
`exp (-2 * (N * p_lo - g) ^ 2 / N)`. -/
private theorem jks_bad_prob_le {N r : ℕ} {g : ℝ} (hN : 0 < N)
    (hgap : g ≤ N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))))
    (x : BitString (2 * r + 1)) (i : Fin (2 * r + 1)) :
    let q := Probability.PMF.pi (fun _ : Fin N =>
      Probability.PMF.uniformOfFintype (BitString (2 * r + 1)))
    let u : (Fin N → BitString (2 * r + 1)) → BitString N := fun Rs j => jksAliceBit x (Rs j)
    let v : (Fin N → BitString (2 * r + 1)) → BitString N := fun Rs j => Rs j i
    (q.toOuterMeasure {Rs |
      if x i then (N : ℝ) / 2 - g < (hammingDist (u Rs) (v Rs) : ℝ)
      else (hammingDist (u Rs) (v Rs) : ℝ) < (N : ℝ) / 2 + g}).toReal ≤
      Real.exp (-2 * (N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - g) ^ 2 / N) := by
  intro q u v
  set p_r : ℝ := ((2 * r).choose r : ℝ) / 2 ^ (2 * r + 1)
  set p_lo : ℝ := 1 / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ)))
  have hp : p_lo ≤ p_r := jksBias_ge r
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hmargin : 0 ≤ p_lo - g / N :=
    sub_nonneg.2 ((div_le_iff₀ hNR).2 (by simpa [p_lo, div_eq_mul_inv, mul_comm] using hgap))
  set γ : ℝ := p_r - g / N
  have hγ_ge : p_lo - g / N ≤ γ := by linarith
  have hγ0 : 0 ≤ γ := hmargin.trans hγ_ge
  let score : Fin N → BitString (2 * r + 1) → ℝ :=
    fun _ R => if jksAliceBit x R ≠ R i then 1 else 0
  have hscore_Icc : ∀ (j : Fin N) (R : BitString (2 * r + 1)),
      R ∈ (Probability.PMF.uniformOfFintype (BitString (2 * r + 1))).support →
        score j R ∈ Set.Icc (0 : ℝ) 1 := fun _ R _ => by
    simp only [score]
    split_ifs <;> norm_num
  have hsum_hd : ∀ Rs : Fin N → BitString (2 * r + 1),
      ∑ j : Fin N, score j (Rs j) = (hammingDist (u Rs) (v Rs) : ℝ) := fun Rs => by
    change ∑ j : Fin N, (if u Rs j ≠ v Rs j then (1 : ℝ) else 0) = (hammingDist (u Rs) (v Rs) : ℝ)
    rw [sum_boole, hammingDist]
  have hmean : ∑ j : Fin N, ∑ R : BitString (2 * r + 1),
      (Probability.PMF.uniformOfFintype (BitString (2 * r + 1)) R).toReal * score j R =
        N * (if x i then 1 / 2 - p_r else 1 / 2 + p_r) := by
    simp only [score]
    simp_rw [jks_single_expect x i]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNγ : (N : ℝ) * γ = (N : ℝ) * p_r - g := by
    simp only [γ]
    field_simp
  have hexp_le : Real.exp (-2 * N * γ ^ 2) ≤
      Real.exp (-2 * (N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - g) ^ 2 / N) := by
    refine Real.exp_le_exp.2 ?_
    have hsq : (p_lo - g / N) ^ 2 ≤ γ ^ 2 := by nlinarith
    have hrew : -2 * (N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - g) ^ 2 / N =
        -2 * N * (p_lo - g / N) ^ 2 := by
      simp only [p_lo]
      field_simp
    rw [hrew]
    nlinarith
  cases hx : x i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hhoeff := Probability.PMF.pi_sum_le_mean_sub_card_mul
      (fun _ : Fin N => Probability.PMF.uniformOfFintype (BitString (2 * r + 1)))
      score hscore_Icc hγ0
    rw [Fintype.card_fin] at hhoeff
    refine (Probability.PMF.toOuterMeasure_toReal_mono q fun Rs hRs => ?_).trans
      (hhoeff.trans hexp_le)
    simp only [Set.mem_ofPred_eq, hsum_hd, hmean, hx, Bool.false_eq_true, ↓reduceIte] at hRs ⊢
    linarith
  · simp only [↓reduceIte]
    have hhoeff := Probability.PMF.pi_sum_ge_mean_add_card_mul
      (fun _ : Fin N => Probability.PMF.uniformOfFintype (BitString (2 * r + 1)))
      score hscore_Icc hγ0
    rw [Fintype.card_fin] at hhoeff
    refine (Probability.PMF.toOuterMeasure_toReal_mono q fun Rs hRs => ?_).trans
      (hhoeff.trans hexp_le)
    simp only [Set.mem_ofPred_eq, hsum_hd, hmean, hx, ↓reduceIte] at hRs ⊢
    linarith

private theorem nonneg_delta_of_solvesOneWayGapHamming {N b r : ℕ} {g δ : ℝ} (hN : 0 < N)
    (hgap : g ≤ N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))))
    {μ : PMF ((BitString N → BitString b) × (BitString b → BitString N → Bool))}
    (hμ : SolvesOneWayGapHamming μ g δ) : 0 ≤ δ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (2 * (2 * r + 1 : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hg_le : g ≤ (N : ℝ) / 2 :=
    hgap.trans (div_le_div_of_nonneg_left hN0.le (by norm_num) (by linarith))
  exact ENNReal.toReal_nonneg.trans
    (hμ.1 (fun _ => false) (fun _ => false) (by simpa [hammingDist_self] using hg_le))

private theorem jks_pointwise_error_le {N b r : ℕ} {g δ τ : ℝ} (hN : 0 < N)
    (hgap : g ≤ N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))))
    (hhoeff : Real.exp (-2 * (N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - g) ^ 2 / N) ≤ τ)
    (μ : PMF ((BitString N → BitString b) × (BitString b → BitString N → Bool)))
    (hμ : SolvesOneWayGapHamming μ g δ)
    (x : BitString (2 * r + 1)) (i : Fin (2 * r + 1)) :
    let q := Probability.PMF.pi (fun _ : Fin N =>
      Probability.PMF.uniformOfFintype (BitString (2 * r + 1)))
    ∑ Rs : Fin N → BitString (2 * r + 1), (q Rs).toReal *
      (∑ p, (μ p).toReal *
        (if p.2 (p.1 (fun j => jksAliceBit x (Rs j))) (fun j => Rs j i) ≠ x i then
          (1 : ℝ) else 0)) ≤ δ + τ := by
  intro q
  let u : (Fin N → BitString (2 * r + 1)) → BitString N := fun Rs j => jksAliceBit x (Rs j)
  let v : (Fin N → BitString (2 * r + 1)) → BitString N := fun Rs j => Rs j i
  let bad : Set (Fin N → BitString (2 * r + 1)) := {Rs |
    if x i then (N : ℝ) / 2 - g < (hammingDist (u Rs) (v Rs) : ℝ)
    else (hammingDist (u Rs) (v Rs) : ℝ) < (N : ℝ) / 2 + g}
  have hδ0 : 0 ≤ δ := nonneg_delta_of_solvesOneWayGapHamming hN hgap hμ
  have hstep : ∀ Rs : Fin N → BitString (2 * r + 1),
      (∑ p, (μ p).toReal * (if p.2 (p.1 (u Rs)) (v Rs) ≠ x i then (1 : ℝ) else 0)) ≤
        δ + 1 * (if Rs ∈ bad then (1 : ℝ) else 0) := by
    intro Rs
    by_cases hRs : Rs ∈ bad
    · simp only [hRs, ↓reduceIte, mul_one]
      have hle1 : ∑ p, (μ p).toReal *
          (if p.2 (p.1 (u Rs)) (v Rs) ≠ x i then (1 : ℝ) else 0) ≤ 1 :=
        Probability.PMF.sum_mul_le μ _ 1 fun p => by split_ifs <;> norm_num
      linarith
    · simp only [hRs, ↓reduceIte, mul_zero, add_zero]
      have hprob : (∑ p, (μ p).toReal *
          (if p.2 (p.1 (u Rs)) (v Rs) ≠ x i then (1 : ℝ) else 0)) =
          (μ.toOuterMeasure {p | p.2 (p.1 (u Rs)) (v Rs) ≠ x i}).toReal := by
        rw [Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
        refine sum_congr rfl fun p _ => ?_
        by_cases hp : p.2 (p.1 (u Rs)) (v Rs) ≠ x i <;> simp [hp]
      rw [hprob]
      cases hx : x i
      · simp only [bad, Set.mem_ofPred_eq, hx, Bool.false_eq_true, ↓reduceIte, not_lt] at hRs
        exact hμ.2 (u Rs) (v Rs) hRs
      · simp only [bad, Set.mem_ofPred_eq, hx, ↓reduceIte, not_lt] at hRs
        exact hμ.1 (u Rs) (v Rs) hRs
  have hle := Probability.PMF.sum_le_affine q hstep
  rw [one_mul, ← Probability.PMF.toOuterMeasure_toReal_eq_sum_ite] at hle
  have hbad_le : (q.toOuterMeasure bad).toReal ≤ τ := (jks_bad_prob_le hN hgap x i).trans hhoeff
  linarith

/-- **Jayram–Kumar–Sivakumar one-way Gap-Hamming Distance lower bound**
[JayramKumarSivakumar2008]: for any `N > 0`, `r`, `0 ≤ η`, and `δ + τ ≤ 1 / 2 - 2 * η`, if a
public-coin one-way `b`-bit solver solves `GHD_N` with gap `g` and error `δ`, and the JKS
Hoeffding margin at `ℓ = 2 * r + 1` satisfies
`exp (-2 * (N / (2 √(2 ℓ)) - g) ^ 2 / N) ≤ τ`, then
`2 * η * exp (2 * η ^ 2 * (2 * r + 1)) ≤ 2 ^ b`. -/
theorem oneWay_gapHamming_lower_bound {N b r : ℕ} {g δ τ η : ℝ}
    (hN : 0 < N) (hη0 : 0 ≤ η) (hδτ : δ + τ ≤ 1 / 2 - 2 * η)
    (hgap : g ≤ N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))))
    (hhoeff : Real.exp (-2 * (N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - g) ^ 2 / N) ≤ τ)
    (μ : PMF ((BitString N → BitString b) × (BitString b → BitString N → Bool)))
    (hμ : SolvesOneWayGapHamming μ g δ) :
    2 * η * Real.exp (2 * η ^ 2 * (2 * r + 1)) ≤ 2 ^ b := by
  set ℓ := 2 * r + 1
  have hδ0 : 0 ≤ δ := nonneg_delta_of_solvesOneWayGapHamming hN hgap hμ
  have hτ0 : 0 ≤ τ := (Real.exp_pos _).le.trans hhoeff
  have hη : η ≤ 1 / 2 := by linarith
  let q := Probability.PMF.pi (fun _ : Fin N =>
    Probability.PMF.uniformOfFintype (BitString ℓ))
  let u : BitString ℓ → (Fin N → BitString ℓ) → BitString N :=
    fun x Rs j => jksAliceBit x (Rs j)
  let v : Fin ℓ → (Fin N → BitString ℓ) → BitString N :=
    fun i Rs j => Rs j i
  -- Fix the public vectors and the protocol jointly, before the INDEX input is known.
  obtain ⟨⟨Rs, p⟩, -, hdist⟩ := Probability.PMF.exists_mem_support_sum_hammingDist_le
    (q.bind fun Rs => μ.map (Rs, ·)) (fun x : BitString ℓ => x)
    (fun ⟨Rs, p⟩ x i => p.2 (p.1 (u x Rs)) (v i Rs)) (ε := 1 / 2 - 2 * η) fun x i => by
      rw [Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Probability.PMF.sum_bind_mul]
      simp only [Probability.PMF.sum_map_mul, Set.mem_ofPred_eq]
      exact (jks_pointwise_error_le hN hgap hhoeff μ hμ x i).trans hδτ
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at hdist
  simpa only [ℓ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    oneWay_index_lower_bound_exp hη0 hη (fun x => p.1 (u x Rs)) (fun m i => p.2 m (v i Rs)) hdist

private theorem jks_one_third_hoeffding_le {N r : ℕ} (h72 : 72 * (2 * r + 1) ≤ N) :
    Real.sqrt N ≤ N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) ∧
    Real.exp (-2 * (N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - Real.sqrt N) ^ 2 / N) ≤
      1 / 81 := by
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
  have h3sqrt : 3 * Real.sqrt N ≤ N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : (3 * Real.sqrt N * (2 * Real.sqrt (2 * (2 * r + 1 : ℝ)))) ^ 2 ≤ (N : ℝ) ^ 2 := by
      have h1 : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hNR.le
      have h2 : (Real.sqrt (2 * (2 * r + 1 : ℝ))) ^ 2 = 2 * (2 * r + 1 : ℝ) :=
        Real.sq_sqrt (by positivity)
      have h72R : 72 * (2 * r + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h72
      calc (3 * Real.sqrt N * (2 * Real.sqrt (2 * (2 * r + 1 : ℝ)))) ^ 2
          = 36 * (Real.sqrt N) ^ 2 * (Real.sqrt (2 * (2 * r + 1 : ℝ))) ^ 2 := by ring
        _ = 72 * (2 * r + 1 : ℝ) * (N : ℝ) := by
            rw [h1, h2]
            ring
        _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right h72R hNR.le
        _ = (N : ℝ) ^ 2 := by ring
    nlinarith [Real.sqrt_nonneg N, Real.sqrt_nonneg (2 * (2 * r + 1 : ℝ))]
  refine ⟨by linarith [Real.sqrt_nonneg N], ?_⟩
  have hdiff : 2 * Real.sqrt N ≤ N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - Real.sqrt N := by
    linarith
  have hsq : 4 * (N : ℝ) ≤ (N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - Real.sqrt N) ^ 2 := by
    have h1 : (2 * Real.sqrt N) ^ 2 = 4 * (N : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hNR.le]
      norm_num
    nlinarith [Real.sqrt_nonneg N]
  have hexp_le : -2 * (N / (2 * Real.sqrt (2 * (2 * r + 1 : ℝ))) - Real.sqrt N) ^ 2 / N ≤ -8 := by
    rw [div_le_iff₀ hNR]
    linarith
  have h3 := Real.exp_neg_two_le_one_third
  real_log [h3]

/-- **Jayram–Kumar–Sivakumar `Ω(N)` one-way Gap-Hamming Distance bound at error `1 / 3`**
[JayramKumarSivakumar2008]: any public-coin one-way `b`-bit solver for `GHD_N` with gap `√N` and
error at most `1 / 3` satisfies `N ≤ 7056 * b + 21312`. -/
theorem oneWay_gapHamming_lower_bound_one_third {N b : ℕ}
    (μ : PMF ((BitString N → BitString b) × (BitString b → BitString N → Bool)))
    (hμ : SolvesOneWayGapHamming μ (Real.sqrt N) (1 / 3)) :
    N ≤ 7056 * b + 21312 := by
  by_cases hN72 : N < 72
  · omega
  push Not at hN72
  set r := (N / 72 - 1) / 2
  set ℓ := 2 * r + 1
  have h72ℓ : 72 * ℓ ≤ N := by omega
  have hN_hi : N ≤ 72 * (ℓ + 2) := by omega
  have hNpos : 0 < N := by omega
  obtain ⟨hgap, hhoeff⟩ := jks_one_third_hoeffding_le (N := N) (r := r) h72ℓ
  have hbound := oneWay_gapHamming_lower_bound (r := r) (δ := 1 / 3) (τ := 1 / 81) (η := 1 / 14)
    hNpos (by norm_num) (by norm_num) hgap hhoeff μ hμ
  have h7le : (7 : ℝ) ≤ Real.exp 3 :=
    (by norm_num : (7 : ℝ) ≤ 2 ^ 3).trans
      (by simpa only [Nat.cast_ofNat] using Real.two_pow_le_exp 3)
  have h2b : (2 : ℝ) ^ b ≤ Real.exp (b : ℝ) := Real.two_pow_le_exp b
  have hℓcast : (ℓ : ℝ) = 2 * (r : ℝ) + 1 := by
    simp only [ℓ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hℓ_le_R : (ℓ : ℝ) ≤ 98 * ((b : ℝ) + 3) := by
    have hsimp : 2 * (1 / 14 : ℝ) ^ 2 * (2 * (r : ℝ) + 1) = (ℓ : ℝ) / 98 := by
      rw [← hℓcast]
      ring
    have h1 : Real.exp ((ℓ : ℝ) / 98) ≤ 7 * (2 : ℝ) ^ b := by
      rw [hsimp] at hbound
      linarith
    have hexp : Real.exp ((ℓ : ℝ) / 98) ≤ Real.exp ((b : ℝ) + 3) := by real_log [h1, h7le, h2b]
    linarith [Real.exp_le_exp.1 hexp]
  have hℓ_le : ℓ ≤ 98 * (b + 3) := by exact_mod_cast hℓ_le_R
  omega

end Cslib.Streaming
