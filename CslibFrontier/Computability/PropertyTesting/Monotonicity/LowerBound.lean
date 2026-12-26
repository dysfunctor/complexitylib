/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.LocalTest
public import CslibFrontier.Computability.PropertyTesting.Monotonicity.Basic
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Foundations.Data.BitString.Weight

import CslibFrontier.Computability.DecisionTree.Leaves
import CslibFrontier.Probability.Minimax.Counting
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fischer–Lehman–Newman–Raskhodnikova–Rubinfeld–Samorodnitsky monotonicity testing lower bounds

This module proves the **Fischer–Lehman–Newman–Raskhodnikova–Rubinfeld–Samorodnitsky (STOC 2002)**
unconditional one-sided monotonicity testing lower bounds on the Boolean hypercube `{0, 1} ^ n`:
`Ω(√n)` queries for **non-adaptive** one-sided testers (`PCP.LocalTest`, matching
`CslibFrontier/Computability/PropertyTesting/Monotonicity/EdgeTester.lean`) and `Ω(log n)` queries
for **adaptive** one-sided testers (`RandomizedDecisionTree`, matching
`CslibFrontier/Computability/PropertyTesting/LinearityLowerBound.lean`).

## Proof overview

1. **Truncated anti-dictators (`truncatedAntiDictator n i`):**
   For each coordinate `i : Fin n`, `truncatedAntiDictator n i x` outputs `true` when
   `weight x > n / 2 + √n`, `false` when `weight x < n / 2 - √n`, and `!x i` inside the middle
   band `[n / 2 - √n, n / 2 + √n]`.
   * **Constant distance from monotone (`one_div_six_le_relDistMonotone_truncatedAntiDictator`):**
     By the exact second-moment identity `∑ z : BitString m, (2 * weight z - m) ^ 2 = m * 2 ^ m`
     and Chebyshev's inequality, for every `n ≥ 16` at least `1 / 3` of the `2 ^ (n - 1)` edges in
     direction `i` lie entirely inside the middle band and are therefore violated. Canonical
     `BitString.card_violatedEdges_le_distMonotone` immediately yields
     `1 / 6 ≤ relDistMonotone (truncatedAntiDictator n i)` (and `1 / 4 ≤ relDistMonotone` for
     `n ≥ 64`).
   * **Band localization (`truncatedAntiDictator_violation_mem_band`):**
     Any violated pair `x ≤ y` with `f x = true` and `f y = false` must have both `x` and `y` in
     the middle band `[n / 2 - √n, n / 2 + √n]` with `x i = false` and `y i = true`.
2. **Spanning-forest coordinate coverage (`card_caughtCoords_le`):**
   For any finite query set `Q ⊆ BitString n` lying inside a Hamming-weight band `[a, b]`,
   a minimal comparability-component partition `P` of `Q` yields at most `#Q - 1` comparable pairs
   `(u, v)` (`u ≤ v`, so `#{i | u i ≠ v i} = weight v - weight u ≤ b - a`) whose differing
   coordinates cover every coordinate `i` flipped by any comparable pair `x ≤ y` in `Q`. Hence
   at most `(#Q - 1) * (b - a)` truncated anti-dictators have a violated pair inside `Q`.
3. **One-sided monotone extension (`exists_monotone_eqOn_of_no_violation`):**
   Any one-sided tester accepting all monotone functions can reject `f` on a query set `Q` only
   when `Q` contains a violated pair `x ≤ y` with `f x = true` and `f y = false` (otherwise
   `g z := ∃ x ∈ Q, x ≤ z ∧ f x = true` is a monotone extension agreeing with `f` on `Q`).
4. **Yao averaging → `Ω(√n)` non-adaptive & `Ω(log n)` adaptive bounds:**
   * `flnrs_nonadaptive_localTest_lower`, `flnrs_nonadaptive_localTest_one_third`: any one-sided
     `PCP.LocalTest` rejecting every `(1 / 6)`-far function with probability at least `δ` makes
     `|Q|` queries satisfying `δ * n ≤ 2 * √n * (|Q| - 1)` (at `δ = 2 / 3`:
     `n ≤ 3 * √n * |Q|`, hence `√n / 3 ≤ |Q|`).
   * `flnrs_adaptive_randomizedDecisionTree_lower`, `flnrs_adaptive_one_third`: every depth-`d`
     adaptive decision tree touches at most `2 ^ d - 1` distinct query nodes across all paths,
     giving `δ * n ≤ 2 * √n * (2 ^ μ.depth - 1)` (at `δ = 2 / 3`: `n ≤ 3 * √n * 2 ^ μ.depth`,
     hence `Nat.clog 2 (Nat.sqrt n / 3) ≤ μ.depth`).

## Main definitions

* `Cslib.BitString.truncatedAntiDictator`: the middle-band truncated anti-dictator in direction `i`.

## Main results

* `Cslib.BitString.one_div_six_le_relDistMonotone_truncatedAntiDictator`,
  `Cslib.BitString.one_div_four_le_relDistMonotone_truncatedAntiDictator`: `truncatedAntiDictator`
  is `1 / 6`-far from monotone for all `n ≥ 16` (`1 / 4`-far for all `n ≥ 64`).
* `Cslib.BitString.flnrs_nonadaptive_localTest_lower`,
  `Cslib.BitString.flnrs_nonadaptive_localTest_one_third`: `Ω(√n)` query lower bound for
  non-adaptive one-sided monotonicity testers (`PCP.LocalTest`).
* `Cslib.BitString.flnrs_adaptive_randomizedDecisionTree_lower`,
  `Cslib.BitString.flnrs_adaptive_one_third`: `Ω(log n)` query lower bound for adaptive one-sided
  monotonicity testers (`RandomizedDecisionTree`).

## References

* [E. Fischer, E. Lehman, I. Newman, S. Raskhodnikova, R. Rubinfeld, and A. Samorodnitsky,
  *Monotonicity Testing over General Poset
  Domains*][FischerLehmanNewmanRaskhodnikovaRubinfeldSamorodnitsky2002]
-/

public section

namespace Cslib

open Finset Function

/-! ### Part 1: Truncated anti-dictators and distance from monotone -/

namespace BitString

/-- The middle-band **truncated anti-dictator** in direction `i : Fin n`: `true` above weight
`n / 2 + √n`, `false` below weight `n / 2 - √n`, and `!x i` inside `[n / 2 - √n, n / 2 + √n]`
([Fischer et al., Section 7, proof of Theorem
19][FischerLehmanNewmanRaskhodnikovaRubinfeldSamorodnitsky2002]). -/
@[expose] def truncatedAntiDictator (n : ℕ) (i : Fin n) (x : BitString n) : Bool :=
  if n / 2 + Nat.sqrt n < weight x then true
  else if weight x < n / 2 - Nat.sqrt n then false
  else !x i

/-- Every violated pair `x ≤ y` of `truncatedAntiDictator n i` lies inside the middle band
`[n / 2 - √n, n / 2 + √n]` and flips coordinate `i` from `false` to `true`. -/
private theorem truncatedAntiDictator_violation_mem_band {n : ℕ} {i : Fin n} {x y : BitString n}
    (hxy : x ≤ y) (hx : truncatedAntiDictator n i x = true)
    (hy : truncatedAntiDictator n i y = false) :
    (n / 2 - Nat.sqrt n ≤ weight x ∧ weight x ≤ n / 2 + Nat.sqrt n) ∧
    (n / 2 - Nat.sqrt n ≤ weight y ∧ weight y ≤ n / 2 + Nat.sqrt n) ∧
    x i = false ∧ y i = true := by
  have hw : weight x ≤ weight y := monotone_weight hxy
  have hx_hi : ¬ n / 2 + Nat.sqrt n < weight x := by
    intro hgt
    have hy_gt : n / 2 + Nat.sqrt n < weight y := lt_of_lt_of_le hgt hw
    simp [truncatedAntiDictator, hy_gt] at hy
  have hy_lo : ¬ weight y < n / 2 - Nat.sqrt n := by
    intro hlt
    have hx_lt : weight x < n / 2 - Nat.sqrt n := lt_of_le_of_lt hw hlt
    simp [truncatedAntiDictator, hx_hi, hx_lt] at hx
  have hx_lo : ¬ weight x < n / 2 - Nat.sqrt n := by
    intro hlt
    simp [truncatedAntiDictator, hx_hi, hlt] at hx
  have hy_hi : ¬ n / 2 + Nat.sqrt n < weight y := by
    intro hgt
    simp [truncatedAntiDictator, hgt] at hy
  simp only [truncatedAntiDictator, hx_hi, hx_lo, ↓reduceIte, Bool.not_eq_true'] at hx
  simp only [truncatedAntiDictator, hy_hi, hy_lo, ↓reduceIte, Bool.not_eq_false'] at hy
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hx, hy⟩

/-- Exact second moment of centered Hamming weight on `BitString m`:
`∑ z : BitString m, (2 * weight z - m) ^ 2 = m * 2 ^ m`. -/
private theorem sum_sq_two_mul_weight_sub :
    ∀ m : ℕ, ∑ z : BitString m, (2 * (weight z : ℤ) - (m : ℤ)) ^ 2 = (m : ℤ) * 2 ^ m
  | 0 => by simp [weight]
  | m + 1 => by
    let e : BitString (m + 1) ≃ Bool × BitString m :=
      ⟨fun z => (z 0, fun j => z j.succ), fun p => Fin.cons p.1 p.2,
        fun z => funext fun i => by cases i using Fin.cases <;> rfl,
        fun ⟨b, z⟩ => by ext <;> rfl⟩
    rw [Fintype.sum_equiv e _
        (fun p => (2 * ((p.1.toNat : ℤ) + (weight p.2 : ℤ)) - (m + 1 : ℤ)) ^ 2)]
    · rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hterm : ∀ z : BitString m,
          (2 * ((true.toNat : ℤ) + (weight z : ℤ)) - (m + 1 : ℤ)) ^ 2 +
            (2 * ((false.toNat : ℤ) + (weight z : ℤ)) - (m + 1 : ℤ)) ^ 2 =
          2 * (2 * (weight z : ℤ) - (m : ℤ)) ^ 2 + 2 := fun z => by
        simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero]
        ring
      rw [← Finset.sum_add_distrib]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sq_two_mul_weight_sub m,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    · intro z
      have hw : weight z = (z 0).toNat + weight (fun j : Fin m => z j.succ) := weight_cons_succ z
      simp only [e, Equiv.coe_fn_mk, hw, Nat.cast_add, Nat.cast_one]

/-- Weight of inserting `false` at position `i` equals the weight of the shorter bit string. -/
private theorem weight_insertNth_false {m : ℕ} (i : Fin (m + 1)) (z : BitString m) :
    weight (Fin.insertNth i false z) = weight z := by
  rw [weight_eq_sum_toNat, weight_eq_sum_toNat]
  rw [Fin.sum_univ_succAbove _ i]
  simp

/-- Every `z : BitString m` in the strict central band inserts at `i` to a violated `i`-edge of
`truncatedAntiDictator (m + 1) i`. -/
private theorem card_good_le_violatedEdges_truncatedAntiDictator {m : ℕ}
    (i : Fin (m + 1)) (ht4 : 4 ≤ Nat.sqrt (m + 1)) :
    #{z : BitString m |
        (2 * (weight z : ℤ) - (m : ℤ)) ^ 2 < 4 * ((Nat.sqrt (m + 1) - 1 : ℕ) : ℤ) ^ 2} ≤
      #(violatedEdges (truncatedAntiDictator (m + 1) i) i) := by
  set t := Nat.sqrt (m + 1)
  refine card_le_card_of_injOn (fun z => Fin.insertNth i false z) ?_ ?_
  · intro z hz
    have hlt : (2 * (weight z : ℤ) - (m : ℤ)) ^ 2 < (2 * ((t - 1 : ℕ) : ℤ)) ^ 2 := by
      have h := (mem_filter.1 (mem_coe.1 hz)).2
      linarith
    have habs : |2 * (weight z : ℤ) - (m : ℤ)| < 2 * ((t - 1 : ℕ) : ℤ) := by
      have hpos : (0 : ℤ) ≤ 2 * ((t - 1 : ℕ) : ℤ) := by positivity
      nlinarith [sq_abs (2 * (weight z : ℤ) - (m : ℤ)), abs_nonneg (2 * (weight z : ℤ) - (m : ℤ))]
    have hlo_int : -(2 * ((t - 1 : ℕ) : ℤ)) < 2 * (weight z : ℤ) - (m : ℤ) :=
      (abs_lt.1 habs).1
    have hhi_int : 2 * (weight z : ℤ) - (m : ℤ) < 2 * ((t - 1 : ℕ) : ℤ) :=
      (abs_lt.1 habs).2
    have hband_lo : (m + 1) / 2 - t ≤ weight z := by omega
    have hband_hi : weight z + 1 ≤ (m + 1) / 2 + t := by omega
    rw [mem_coe, mem_violatedEdges]
    refine ⟨Fin.insertNth_apply_same (α := fun _ => Bool) i false z, ?_, ?_⟩
    · have hw : weight (Fin.insertNth i false z) = weight z := weight_insertNth_false i z
      simp only [truncatedAntiDictator, hw,
        Fin.insertNth_apply_same (α := fun _ => Bool), Bool.not_false]
      split_ifs
      · dsimp only [t] at hband_hi
        omega
      · dsimp only [t] at hband_lo
        omega
      · rfl
    · have hw : weight (update (Fin.insertNth i false z) i true) = weight z + 1 := by
        rw [weight_update_true (Fin.insertNth_apply_same (α := fun _ => Bool) i false z),
          weight_insertNth_false]
      simp only [truncatedAntiDictator, hw, update_self, Bool.not_true]
      split_ifs
      · dsimp only [t] at hband_hi
        omega
      · dsimp only [t] at hband_lo
        omega
      · rfl
  · intro z₁ _ z₂ _ h
    funext j
    have hj := congrFun h (i.succAbove j)
    simpa [Fin.insertNth_apply_succAbove] using hj

/-- General violated-edge lower bound for `truncatedAntiDictator n i` via Chebyshev's inequality. -/
private theorem chebyshev_violatedEdges_truncatedAntiDictator {n a b : ℕ} (hn : 16 ≤ n) (i : Fin n)
    (hcheb : a * (n - 1) ≤ b * (4 * (Nat.sqrt n - 1) ^ 2)) :
    (a - b) * 2 ^ (n - 1) ≤ a * #(violatedEdges (truncatedAntiDictator n i) i) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set t := Nat.sqrt (m + 1)
  have ht4 : 4 ≤ t := by
    dsimp only [t]
    rw [Nat.le_sqrt]
    omega
  let bad : Finset (BitString m) :=
    univ.filter fun z => 4 * ((t - 1 : ℕ) : ℤ) ^ 2 ≤ (2 * (weight z : ℤ) - (m : ℤ)) ^ 2
  let good : Finset (BitString m) :=
    univ.filter fun z => (2 * (weight z : ℤ) - (m : ℤ)) ^ 2 < 4 * ((t - 1 : ℕ) : ℤ) ^ 2
  have hpart : #bad + #good = 2 ^ m := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (BitString m)))
      (fun z => 4 * ((t - 1 : ℕ) : ℤ) ^ 2 ≤ (2 * (weight z : ℤ) - (m : ℤ)) ^ 2)
    simp only [not_le] at h
    simpa [bad, good, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
  have hmarkov_int : (#bad : ℤ) * (4 * ((t - 1 : ℕ) : ℤ) ^ 2) ≤ (m : ℤ) * 2 ^ m := by
    calc (#bad : ℤ) * (4 * ((t - 1 : ℕ) : ℤ) ^ 2)
        = ∑ _z ∈ bad, (4 * ((t - 1 : ℕ) : ℤ) ^ 2) := by simp
      _ ≤ ∑ z ∈ bad, (2 * (weight z : ℤ) - (m : ℤ)) ^ 2 :=
          Finset.sum_le_sum fun z hz => (mem_filter.1 hz).2
      _ ≤ ∑ z : BitString m, (2 * (weight z : ℤ) - (m : ℤ)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun z => sq_nonneg _
      _ = (m : ℤ) * 2 ^ m := sum_sq_two_mul_weight_sub m
  have hmarkov : #bad * (4 * (t - 1) ^ 2) ≤ m * 2 ^ m := by exact_mod_cast hmarkov_int
  have hgood_le : #good ≤ #(violatedEdges (truncatedAntiDictator (m + 1) i) i) :=
    card_good_le_violatedEdges_truncatedAntiDictator i ht4
  have hbad_le : a * #bad ≤ b * 2 ^ m := by
    have hpos : 0 < 4 * (t - 1) ^ 2 := Nat.mul_pos (by decide) (pow_pos (by omega) 2)
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc a * #bad * (4 * (t - 1) ^ 2)
        = a * (#bad * (4 * (t - 1) ^ 2)) := by ring
      _ ≤ a * (m * 2 ^ m) := Nat.mul_le_mul_left a hmarkov
      _ = (a * m) * 2 ^ m := by ring
      _ ≤ (b * (4 * (t - 1) ^ 2)) * 2 ^ m := Nat.mul_le_mul_right _ (by simpa using hcheb)
      _ = b * 2 ^ m * (4 * (t - 1) ^ 2) := by ring
  have hnat : a * #bad + a * #good = a * 2 ^ m := by rw [← mul_add, hpart]
  have hfin : (a - b) * 2 ^ m ≤ a * #good := by
    rcases le_or_gt a b with hab | hab
    · simp [Nat.sub_eq_zero_of_le hab]
    · rw [Nat.sub_mul]
      omega
  simpa using hfin.trans (Nat.mul_le_mul_left a hgood_le)

/-- Converts a quadratic Chebyshev inequality on `t = Nat.sqrt n ≥ k` into a relative distance
lower bound `(a - b) / (2 * a) ≤ relDistMonotone (truncatedAntiDictator n i)`. -/
private theorem relDistMonotone_truncatedAntiDictator_ge_of_sqrt {n k a b : ℕ}
    (hn : 16 ≤ n) (hk : k * k ≤ n) (i : Fin n) (ha : 0 < a)
    (hpoly : ∀ t, k ≤ t → a * (t + 1) ^ 2 ≤ b * (4 * (t - 1) ^ 2) + 2 * a) :
    ((a - b : ℕ) : ℝ) / (2 * (a : ℝ)) ≤ relDistMonotone (truncatedAntiDictator n i) := by
  have ht : k ≤ Nat.sqrt n := Nat.le_sqrt.2 hk
  have hn_lt : n < (Nat.sqrt n + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  have hcheb : a * (n - 1) ≤ b * (4 * (Nat.sqrt n - 1) ^ 2) := by
    have h1 := hpoly (Nat.sqrt n) ht
    have h2 : a * (n - 1) + 2 * a ≤ a * (Nat.sqrt n + 1) ^ 2 := by
      have : (n - 1) + 2 ≤ (Nat.sqrt n + 1) ^ 2 := by omega
      nlinarith
    omega
  have hviol := chebyshev_violatedEdges_truncatedAntiDictator hn i hcheb
  have hdist : (a - b) * 2 ^ (n - 1) ≤ a * distMonotone (truncatedAntiDictator n i) :=
    hviol.trans (Nat.mul_le_mul_left a (card_violatedEdges_le_distMonotone _ i))
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ']
  have hnat : (a - b) * 2 ^ n ≤ 2 * a * distMonotone (truncatedAntiDictator n i) := by
    rw [hpow]
    linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.2 ha
  rw [relDistMonotone_eq, Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity)]
  have hcast : ((a - b : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
      (2 * (a : ℝ)) * (distMonotone (truncatedAntiDictator n i) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- For every `n ≥ 16`, `truncatedAntiDictator n i` is `(1 / 6)`-far from monotone. -/
theorem one_div_six_le_relDistMonotone_truncatedAntiDictator {n : ℕ} (hn : 16 ≤ n) (i : Fin n) :
    (1 / 6 : ℝ) ≤ relDistMonotone (truncatedAntiDictator n i) := by
  have h := relDistMonotone_truncatedAntiDictator_ge_of_sqrt (k := 4) (a := 3) (b := 2)
    hn (by omega) i (by decide) fun t ht => by
      have : (t - 1) + 1 = t := by omega
      nlinarith
  norm_num at h
  exact h

/-- For every `n ≥ 64`, `truncatedAntiDictator n i` is `(1 / 4)`-far from monotone. -/
theorem one_div_four_le_relDistMonotone_truncatedAntiDictator {n : ℕ} (hn : 64 ≤ n) (i : Fin n) :
    (1 / 4 : ℝ) ≤ relDistMonotone (truncatedAntiDictator n i) := by
  have h := relDistMonotone_truncatedAntiDictator_ge_of_sqrt (k := 8) (a := 2) (b := 1)
    (by omega) (by omega) i (by decide) fun t ht => by
      have : (t - 1) + 1 = t := by omega
      nlinarith
  norm_num at h
  exact h

/-! ### Part 2: Spanning-forest coordinate coverage in a Hamming-weight band -/

/-- Coordinates on which some comparable pair `x ≤ y` in `Q` flips from `false` to `true`. -/
private def caughtCoords {n : ℕ} (Q : Finset (BitString n)) : Finset (Fin n) :=
  univ.filter fun i => ∃ x ∈ Q, ∃ y ∈ Q, x ≤ y ∧ x i = false ∧ y i = true

/-- For comparable bit strings `x ≤ y`, the number of coordinates where `x` and `y` differ is
`weight y - weight x`. -/
private theorem card_diffCoords_eq_sub_of_le {n : ℕ} {x y : BitString n} (hxy : x ≤ y) :
    #(univ.filter fun i : Fin n => x i ≠ y i) = weight y - weight x := by
  have hsub : (univ.filter fun i : Fin n => x i = true) ⊆
      (univ.filter fun i : Fin n => y i = true) := by
    intro i hi
    have hxi : x i = true := (mem_filter.1 hi).2
    exact mem_filter.2 ⟨mem_univ i, le_antisymm (Bool.le_true _) (hxi ▸ hxy i)⟩
  have heq : (univ.filter fun i : Fin n => x i ≠ y i) =
      (univ.filter fun i : Fin n => y i = true) \ (univ.filter fun i : Fin n => x i = true) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    have hi := hxy i
    cases hx : x i <;> cases hy : y i <;> simp_all [Bool.le_iff_imp]
  rw [heq, card_sdiff_of_subset hsub, weight, weight]

/-- A partition `P` of `Q` into nonempty disjoint parts together with a coordinate cover `U` of
size at most `(#Q - #P) * (b - a)` covering all differing coordinates within each part. -/
private structure BandCoverPartition {n : ℕ} (Q : Finset (BitString n)) (a b : ℕ) where
  P : Finset (Finset (BitString n))
  U : Finset (Fin n)
  nonempty : ∀ C ∈ P, C.Nonempty
  disjoint : (P : Set (Finset (BitString n))).PairwiseDisjoint id
  biUnion_eq : P.biUnion id = Q
  card_U_le : #U ≤ (#Q - #P) * (b - a)
  cover : ∀ C ∈ P, ∀ x ∈ C, ∀ y ∈ C, ∀ i, x i ≠ y i → i ∈ U

open scoped Classical in
private noncomputable def BandCoverPartition.singleton {n a b : ℕ} (Q : Finset (BitString n)) :
    BandCoverPartition Q a b :=
  { P := Q.image Singleton.singleton
    U := ∅
    nonempty := fun C hC => by
      obtain ⟨x, -, rfl⟩ := mem_image.1 hC
      exact singleton_nonempty x
    disjoint := fun C₁ hC₁ C₂ hC₂ hne => by
      obtain ⟨x₁, -, rfl⟩ := mem_image.1 hC₁
      obtain ⟨x₂, -, rfl⟩ := mem_image.1 hC₂
      exact disjoint_singleton.2 fun h => hne (h ▸ rfl)
    biUnion_eq := by
      ext x
      simp
    card_U_le := by simp
    cover := fun C hC x hx y hy i hxy => by
      obtain ⟨z, -, rfl⟩ := mem_image.1 hC
      rw [mem_singleton.1 hx, mem_singleton.1 hy] at hxy
      exact absurd rfl hxy }

private theorem BandCoverPartition.card_P_le {n a b : ℕ} {Q : Finset (BitString n)}
    (B : BandCoverPartition Q a b) : #B.P ≤ #Q := by
  calc #B.P = ∑ _C ∈ B.P, 1 := by simp
    _ ≤ ∑ C ∈ B.P, #C := Finset.sum_le_sum fun C hC => card_pos.2 (B.nonempty C hC)
    _ = #(B.P.biUnion id) := (card_biUnion fun A hA C hC h => B.disjoint hA hC h).symm
    _ = #Q := by rw [B.biUnion_eq]

private theorem BandCoverPartition.merge_cover {n a b : ℕ} {Q : Finset (BitString n)}
    (B : BandCoverPartition Q a b) {C₁ C₂ : Finset (BitString n)} (hC₁ : C₁ ∈ B.P) (hC₂ : C₂ ∈ B.P)
    {x y : BitString n} (hx₁ : x ∈ C₁) (hy₂ : y ∈ C₂) :
    let P' := insert (C₁ ∪ C₂) ((B.P.erase C₁).erase C₂)
    let U' := B.U ∪ univ.filter fun i : Fin n => x i ≠ y i
    ∀ C ∈ P', ∀ u ∈ C, ∀ v ∈ C, ∀ i, u i ≠ v i → i ∈ U' := by
  intro P' U' C hC u hu v hv i huv
  rcases mem_insert.1 hC with rfl | hC'
  · rcases mem_union.1 hu with hu1 | hu2 <;> rcases mem_union.1 hv with hv1 | hv2
    · exact mem_union_left _ (B.cover C₁ hC₁ u hu1 v hv1 i huv)
    · by_cases hux : u i = x i
      · by_cases hxyi : x i = y i
        · exact mem_union_left _ (B.cover C₂ hC₂ y hy₂ v hv2 i (by rwa [← hxyi, ← hux]))
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ i, hxyi⟩)
      · exact mem_union_left _ (B.cover C₁ hC₁ u hu1 x hx₁ i hux)
    · by_cases huy : u i = y i
      · by_cases hxyi : x i = y i
        · exact mem_union_left _ (B.cover C₁ hC₁ x hx₁ v hv1 i (by rwa [hxyi, ← huy]))
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ i, hxyi⟩)
      · exact mem_union_left _ (B.cover C₂ hC₂ u hu2 y hy₂ i huy)
    · exact mem_union_left _ (B.cover C₂ hC₂ u hu2 v hv2 i huv)
  · exact mem_union_left _
      (B.cover C (mem_of_mem_erase (mem_of_mem_erase hC')) u hu v hv i huv)

private theorem BandCoverPartition.merge_biUnion {n a b : ℕ} {Q : Finset (BitString n)}
    (B : BandCoverPartition Q a b) {C₁ C₂ : Finset (BitString n)}
    (hC₁ : C₁ ∈ B.P) (hC₂ : C₂ ∈ B.P) :
    (insert (C₁ ∪ C₂) ((B.P.erase C₁).erase C₂)).biUnion id = Q := by
  classical
  ext z
  simp only [biUnion_insert, mem_union, mem_biUnion, id_eq]
  constructor
  · rintro ((hz | hz) | ⟨C, hC, hz⟩)
    · exact B.biUnion_eq ▸ mem_biUnion.2 ⟨C₁, hC₁, hz⟩
    · exact B.biUnion_eq ▸ mem_biUnion.2 ⟨C₂, hC₂, hz⟩
    · exact B.biUnion_eq ▸ mem_biUnion.2 ⟨C, mem_of_mem_erase (mem_of_mem_erase hC), hz⟩
  · intro hz
    rw [← B.biUnion_eq, mem_biUnion] at hz
    obtain ⟨C, hC, hzC⟩ := hz
    by_cases h1 : C = C₁
    · exact Or.inl (Or.inl (h1 ▸ hzC))
    · by_cases h2 : C = C₂
      · exact Or.inl (Or.inr (h2 ▸ hzC))
      · exact Or.inr ⟨C, mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hC⟩⟩, hzC⟩

/-- Merging two distinct parts joined by a comparable pair `x ≤ y` drops `#P` by `1`. -/
private theorem BandCoverPartition.exists_merge {n a b : ℕ} {Q : Finset (BitString n)}
    (hband : ∀ z ∈ Q, a ≤ weight z ∧ weight z ≤ b) (B : BandCoverPartition Q a b)
    {C₁ C₂ : Finset (BitString n)} (hC₁ : C₁ ∈ B.P) (hC₂ : C₂ ∈ B.P) (hEq : C₁ ≠ C₂)
    {x y : BitString n} (hx₁ : x ∈ C₁) (hy₂ : y ∈ C₂) (hxy : x ≤ y) :
    ∃ B' : BandCoverPartition Q a b, #B'.P = #B.P - 1 := by
  classical
  let P' := insert (C₁ ∪ C₂) ((B.P.erase C₁).erase C₂)
  let diff := univ.filter fun i : Fin n => x i ≠ y i
  let U' := B.U ∪ diff
  have hC₁₂_notMem : C₁ ∪ C₂ ∉ (B.P.erase C₁).erase C₂ := fun hmem => by
    have hC_in : C₁ ∪ C₂ ∈ B.P := mem_of_mem_erase (mem_of_mem_erase hmem)
    have hne1 : C₁ ∪ C₂ ≠ C₁ := (mem_erase.1 (mem_of_mem_erase hmem)).1
    exact disjoint_left.1 (B.disjoint hC_in hC₁ hne1) (mem_union_left C₂ hx₁) hx₁
  have hP'card : #P' = #B.P - 1 := by
    have hC₂_in : C₂ ∈ B.P.erase C₁ := mem_erase.2 ⟨Ne.symm hEq, hC₂⟩
    have h1 : #(B.P.erase C₁) = #B.P - 1 := card_erase_of_mem hC₁
    have h2 : #((B.P.erase C₁).erase C₂) = #B.P - 2 := by
      rw [card_erase_of_mem hC₂_in, h1]
      omega
    have hk2 : 2 ≤ #B.P := one_lt_card.2 ⟨C₁, hC₁, C₂, hC₂, hEq⟩
    rw [card_insert_of_notMem hC₁₂_notMem, h2]
    omega
  refine ⟨⟨P', U', ?_, ?_, B.merge_biUnion hC₁ hC₂, ?_, B.merge_cover hC₁ hC₂ hx₁ hy₂⟩, hP'card⟩
  · intro C hC
    rcases mem_insert.1 hC with rfl | hC'
    · exact ⟨x, mem_union_left C₂ hx₁⟩
    · exact B.nonempty C (mem_of_mem_erase (mem_of_mem_erase hC'))
  · intro A hA C hC hAC
    rcases mem_insert.1 hA with rfl | hA' <;> rcases mem_insert.1 hC with rfl | hC'
    · exact absurd rfl hAC
    · have hC_P := mem_of_mem_erase (mem_of_mem_erase hC')
      exact disjoint_union_left.2
        ⟨B.disjoint hC₁ hC_P (Ne.symm (mem_erase.1 (mem_of_mem_erase hC')).1),
          B.disjoint hC₂ hC_P (Ne.symm (mem_erase.1 hC').1)⟩
    · have hA_P := mem_of_mem_erase (mem_of_mem_erase hA')
      exact disjoint_union_right.2
        ⟨B.disjoint hA_P hC₁ (mem_erase.1 (mem_of_mem_erase hA')).1,
          B.disjoint hA_P hC₂ (mem_erase.1 hA').1⟩
    · exact B.disjoint (mem_of_mem_erase (mem_of_mem_erase hA'))
        (mem_of_mem_erase (mem_of_mem_erase hC')) hAC
  · have hdiff_le : #diff ≤ b - a := by
      rw [card_diffCoords_eq_sub_of_le hxy]
      have hbx := hband x (B.biUnion_eq ▸ mem_biUnion.2 ⟨C₁, hC₁, hx₁⟩)
      have hby := hband y (B.biUnion_eq ▸ mem_biUnion.2 ⟨C₂, hC₂, hy₂⟩)
      omega
    have hk_le := B.card_P_le
    have hk2 : 2 ≤ #B.P := one_lt_card.2 ⟨C₁, hC₁, C₂, hC₂, hEq⟩
    calc #U' ≤ #B.U + #diff := card_union_le B.U diff
      _ ≤ (#Q - #B.P) * (b - a) + (b - a) := Nat.add_le_add B.card_U_le hdiff_le
      _ = (#Q - #P') * (b - a) := by
          rw [hP'card, show #Q - (#B.P - 1) = (#Q - #B.P) + 1 by omega, Nat.add_mul, one_mul]

/-- **Spanning-forest coordinate coverage lemma**: if every point in `Q : Finset (BitString n)`
has Hamming weight in `[a, b]`, then at most `(#Q - 1) * (b - a)` coordinates can flip from
`false` to `true` across any comparable pair `x ≤ y` in `Q`. -/
private theorem card_caughtCoords_le {n a b : ℕ} (Q : Finset (BitString n))
    (hband : ∀ x ∈ Q, a ≤ weight x ∧ weight x ≤ b) :
    #(caughtCoords Q) ≤ (#Q - 1) * (b - a) := by
  classical
  by_cases hQ : Q = ∅
  · subst hQ
    have : caughtCoords (∅ : Finset (BitString n)) = ∅ := by
      ext i
      simp [caughtCoords]
    simp [this]
  have hex : ∃ k, ∃ B : BandCoverPartition Q a b, #B.P = k :=
    ⟨#Q, BandCoverPartition.singleton Q, card_image_of_injective Q singleton_injective⟩
  let k₀ := Nat.find hex
  obtain ⟨B, hPcard⟩ := Nat.find_spec hex
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h0
    have hPe : B.P = ∅ := card_eq_zero.1 (by omega)
    have hbi := B.biUnion_eq
    rw [hPe, biUnion_empty] at hbi
    exact hQ hbi.symm
  have hsame : ∀ x ∈ Q, ∀ y ∈ Q, x ≤ y → ∃ C ∈ B.P, x ∈ C ∧ y ∈ C := by
    intro x hx y hy hxy
    rw [← B.biUnion_eq, mem_biUnion] at hx hy
    obtain ⟨C₁, hC₁, hx₁⟩ := hx
    obtain ⟨C₂, hC₂, hy₂⟩ := hy
    by_cases hEq : C₁ = C₂
    · exact ⟨C₁, hC₁, hx₁, hEq ▸ hy₂⟩
    · exfalso
      obtain ⟨B', hB'card⟩ := B.exists_merge hband hC₁ hC₂ hEq hx₁ hy₂ hxy
      exact Nat.find_min hex (show k₀ - 1 < k₀ by omega) ⟨B', hB'card.trans (by omega)⟩
  have hsub : caughtCoords Q ⊆ B.U := by
    intro i hi
    obtain ⟨x, hx, y, hy, hxy, hxi, hyi⟩ := (mem_filter.1 hi).2
    obtain ⟨C, hC, hxC, hyC⟩ := hsame x hx y hy hxy
    exact B.cover C hC x hxC y hyC i (by simp [hxi, hyi])
  calc #(caughtCoords Q) ≤ #B.U := card_le_card hsub
    _ ≤ (#Q - #B.P) * (b - a) := B.card_U_le
    _ ≤ (#Q - 1) * (b - a) := Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by omega) #Q)

/-- A query set `Q` catches at most `(#Q - 1) * (2 * √n)` truncated anti-dictators. -/
private theorem card_caught_truncatedAntiDictator_le {n : ℕ} (Q : Finset (BitString n)) :
    #{i : Fin n | ∃ x ∈ Q, ∃ y ∈ Q,
        x ≤ y ∧ truncatedAntiDictator n i x = true ∧ truncatedAntiDictator n i y = false} ≤
      (#Q - 1) * (2 * Nat.sqrt n) := by
  classical
  let Qmid := Q.filter fun x => n / 2 - Nat.sqrt n ≤ weight x ∧ weight x ≤ n / 2 + Nat.sqrt n
  have hsub :
      (univ.filter fun i : Fin n => ∃ x ∈ Q, ∃ y ∈ Q,
        x ≤ y ∧ truncatedAntiDictator n i x = true ∧ truncatedAntiDictator n i y = false) ⊆
      caughtCoords Qmid := by
    intro i hi
    obtain ⟨x, hx, y, hy, hxy, hfx, hfy⟩ := (mem_filter.1 hi).2
    obtain ⟨hbx, hby, hxi, hyi⟩ := truncatedAntiDictator_violation_mem_band hxy hfx hfy
    exact mem_filter.2 ⟨mem_univ i, x, mem_filter.2 ⟨hx, hbx⟩, y, mem_filter.2 ⟨hy, hby⟩,
      hxy, hxi, hyi⟩
  have hband : ∀ x ∈ Qmid, n / 2 - Nat.sqrt n ≤ weight x ∧ weight x ≤ n / 2 + Nat.sqrt n :=
    fun _ hx => (mem_filter.1 hx).2
  calc #{i : Fin n | ∃ x ∈ Q, ∃ y ∈ Q,
          x ≤ y ∧ truncatedAntiDictator n i x = true ∧ truncatedAntiDictator n i y = false}
      ≤ #(caughtCoords Qmid) := card_le_card hsub
    _ ≤ (#Qmid - 1) * ((n / 2 + Nat.sqrt n) - (n / 2 - Nat.sqrt n)) :=
        card_caughtCoords_le Qmid hband
    _ ≤ (#Q - 1) * (2 * Nat.sqrt n) :=
        Nat.mul_le_mul (Nat.sub_le_sub_right (card_filter_le _ _) 1) (by omega)

/-! ### Part 3: One-sided monotone extension -/

/-- If `f` has no violated comparable pair inside `Q`, then `f` agrees on `Q` with a monotone
Boolean function `g : BitString n → Bool`. -/
private theorem exists_monotone_eqOn_of_no_violation {n : ℕ} (Q : Finset (BitString n))
    (f : BitString n → Bool)
    (hno : ¬ ∃ x ∈ Q, ∃ y ∈ Q, x ≤ y ∧ f x = true ∧ f y = false) :
    ∃ g : BitString n → Bool, Monotone g ∧ ∀ z ∈ Q, g z = f z := by
  classical
  refine ⟨fun z => decide (∃ x ∈ Q, x ≤ z ∧ f x = true), ?_, ?_⟩
  · intro u v huv
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    rintro ⟨x, hx, hxu, hfx⟩
    exact ⟨x, hx, hxu.trans huv, hfx⟩
  · intro z hz
    cases hfz : f z
    · rw [decide_eq_false_iff_not]
      rintro ⟨x, hx, hxz, hfx⟩
      exact hno ⟨x, hx, z, hz, hxz, hfx, hfz⟩
    · rw [decide_eq_true_eq]
      exact ⟨z, hz, le_rfl, hfz⟩

/-! ### Part 4: `Ω(√n)` lower bound for non-adaptive one-sided testers (`PCP.LocalTest`) -/

/-- Rejection by a one-sided `PCP.LocalTest` on seed `r` forces a violated pair in its query set. -/
private theorem localTest_reject_forces_violation {n : ℕ} {R Q : Type*} [Fintype R] [Nonempty R]
    [Fintype Q] (T : PCP.LocalTest (BitString n) R Q Bool)
    (hcomplete : ∀ g : BitString n → Bool, Monotone g → T.acceptProb g = 1)
    (r : R) (f : BitString n → Bool) (hnot : ¬ T.Passes f r) :
    ∃ x ∈ univ.image (T.query r), ∃ y ∈ univ.image (T.query r),
      x ≤ y ∧ f x = true ∧ f y = false := by
  classical
  by_contra hno
  obtain ⟨g, hg_mono, hgf⟩ := exists_monotone_eqOn_of_no_violation (univ.image (T.query r)) f hno
  have hpass_g : T.Passes g r := (T.acceptProb_eq_one_iff.1 (hcomplete g hg_mono)) r
  have heq_ans : (fun q => g (T.query r q)) = (fun q => f (T.query r q)) :=
    funext fun q => hgf (T.query r q) (mem_image.2 ⟨q, mem_univ q, rfl⟩)
  exact hnot (by simpa [PCP.LocalTest.Passes, heq_ans] using hpass_g)

/-- **FLNRS (2002) non-adaptive one-sided monotonicity testing lower bound**
([Fischer et al., Section 7, Theorem 19 and Lemma
20][FischerLehmanNewmanRaskhodnikovaRubinfeldSamorodnitsky2002]):
for every `n ≥ 16`, any non-adaptive `PCP.LocalTest` on `BitString n` with finite nonempty random
seed type `R` and query layout `Q` that accepts every monotone function with probability `1` and
accepts every `(1 / 6)`-far function with probability at most `1 - δ` satisfies
`δ * n ≤ 2 * √n * (|Q| - 1)`. -/
theorem flnrs_nonadaptive_localTest_lower {n : ℕ} {R Q : Type*} [Fintype R] [Nonempty R] [Fintype Q]
    (hn : 16 ≤ n) (T : PCP.LocalTest (BitString n) R Q Bool) {δ : ℝ}
    (hcomplete : ∀ g : BitString n → Bool, Monotone g → T.acceptProb g = 1)
    (hsound : ∀ f : BitString n → Bool, (1 / 6 : ℝ) ≤ relDistMonotone f →
      T.acceptProb f ≤ 1 - δ) :
    δ * (n : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) * ((Fintype.card Q - 1 : ℕ) : ℝ) := by
  classical
  obtain ⟨r, -, hpass⟩ := Probability.PMF.exists_mem_support_card_filter_le
    (Probability.PMF.uniformOfFintype R) univ
    (fun r i => T.Passes (truncatedAntiDictator n i) r) (ε := 1 - δ) fun i _ => by
      rw [Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      simpa only [PCP.LocalTest.acceptProb_eq_card_div, Set.mem_ofPred_eq] using
        hsound _ (one_div_six_le_relDistMonotone_truncatedAntiDictator hn i)
  have hup : #{i : Fin n | ¬ T.Passes (truncatedAntiDictator n i) r} ≤
      (Fintype.card Q - 1) * (2 * Nat.sqrt n) := by
    let Qset : Finset (BitString n) := univ.image (T.query r)
    have hsub : (univ.filter fun i : Fin n => ¬ T.Passes (truncatedAntiDictator n i) r) ⊆
        univ.filter fun i : Fin n => ∃ x ∈ Qset, ∃ y ∈ Qset,
          x ≤ y ∧ truncatedAntiDictator n i x = true ∧ truncatedAntiDictator n i y = false :=
      fun i hi => mem_filter.2 ⟨mem_univ i,
        localTest_reject_forces_violation T hcomplete r _ (mem_filter.1 hi).2⟩
    have hQcard : #Qset ≤ Fintype.card Q := card_image_le.trans_eq card_univ
    refine (card_le_card hsub).trans ?_
    convert (card_caught_truncatedAntiDictator_le Qset).trans
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hQcard 1)) using 2
  have hsplit := card_filter_add_card_filter_not (s := univ)
    fun i => T.Passes (truncatedAntiDictator n i) r
  rw [card_univ, Fintype.card_fin] at hsplit hpass
  cast_linarith [hsplit, hup]

/-- Standard `1 / 3`-error non-adaptive one-sided monotonicity testing lower bound (`n ≥ 16`,
[Fischer et al., Section 7, Theorem
19][FischerLehmanNewmanRaskhodnikovaRubinfeldSamorodnitsky2002]):
`n ≤ 3 * √n * |Q|`, hence `√n / 3 ≤ |Q|`. -/
theorem flnrs_nonadaptive_localTest_one_third {n : ℕ} {R Q : Type*} [Fintype R] [Nonempty R]
    [Fintype Q] (hn : 16 ≤ n) (T : PCP.LocalTest (BitString n) R Q Bool)
    (hcomplete : ∀ g : BitString n → Bool, Monotone g → T.acceptProb g = 1)
    (hsound : ∀ f : BitString n → Bool, (1 / 6 : ℝ) ≤ relDistMonotone f →
      T.acceptProb f ≤ 1 / 3) :
    n ≤ 3 * Nat.sqrt n * Fintype.card Q := by
  have h := flnrs_nonadaptive_localTest_lower hn T (δ := 2 / 3) hcomplete
    fun f hf => by linarith [hsound f hf]
  have hreal : (n : ℝ) ≤ 3 * (Nat.sqrt n : ℝ) * (Fintype.card Q : ℝ) := by
    cast_nlinarith [Nat.sub_le (Fintype.card Q) 1]
  exact_mod_cast hreal

/-! ### Part 5: `Ω(log n)` lower bound for adaptive one-sided testers (`RandomizedDecisionTree`) -/

/-- Rejection by a tree in the support of a one-sided `RandomizedDecisionTree` forces a violated
pair in `t.allQueries`. -/
private theorem rdt_reject_forces_violation {n : ℕ}
    (μ : RandomizedDecisionTree (BitString n) Bool)
    (hcomplete : ∀ g : BitString n → Bool, Monotone g → μ.errorProb (fun _ => true) g = 0)
    {t : DecisionTree (BitString n) Bool} (ht : t ∈ μ.weights.support)
    (f : BitString n → Bool) (hrej : t.eval f ≠ true) :
    ∃ x ∈ t.allQueries, ∃ y ∈ t.allQueries, x ≤ y ∧ f x = true ∧ f y = false := by
  by_contra hno
  obtain ⟨g, hg_mono, hgf⟩ := exists_monotone_eqOn_of_no_violation t.allQueries f hno
  have heval_g : t.eval g = true :=
    (RandomizedDecisionTree.errorProb_eq_zero_iff.1 (hcomplete g hg_mono)) t ht
  have hagree : ∀ z ∈ t.queries f, g z = f z :=
    fun z hz => hgf z (t.queries_subset_allQueries f hz)
  exact hrej ((t.eval_eq_of_forall_mem_queries hagree).symm.trans heval_g)

/-- Each supported decision tree `t` of depth `≤ μ.depth` rejects at most
`2 * √n * (2 ^ μ.depth - 1)` truncated anti-dictators. -/
private theorem card_rdt_reject_truncatedAntiDictator_le {n : ℕ}
    (μ : RandomizedDecisionTree (BitString n) Bool)
    (hcomplete : ∀ g : BitString n → Bool, Monotone g → μ.errorProb (fun _ => true) g = 0)
    {t : DecisionTree (BitString n) Bool} (ht : t ∈ μ.weights.support) :
    (#{i : Fin n | t.eval (truncatedAntiDictator n i) ≠ true} : ℝ) ≤
      2 * (Nat.sqrt n : ℝ) * ((2 ^ μ.depth - 1 : ℕ) : ℝ) := by
  classical
  have hsub : (univ.filter fun i : Fin n => t.eval (truncatedAntiDictator n i) ≠ true) ⊆
      univ.filter fun i : Fin n => ∃ x ∈ t.allQueries, ∃ y ∈ t.allQueries,
        x ≤ y ∧ truncatedAntiDictator n i x = true ∧ truncatedAntiDictator n i y = false :=
    fun i hi => mem_filter.2 ⟨mem_univ i, rdt_reject_forces_violation μ hcomplete ht _
      (mem_filter.1 hi).2⟩
  have hcard : #t.allQueries ≤ 2 ^ μ.depth - 1 := by
    have hleaf := t.leafCount_le_two_pow_depth
    rw [DecisionTree.leafCount_eq_nodeCount_add_one] at hleaf
    have hpow := Nat.pow_le_pow_right Nat.two_pos (RandomizedDecisionTree.depth_le_depth ht)
    have hnode := t.card_allQueries_le_nodeCount
    omega
  have hnat : #{i : Fin n | t.eval (truncatedAntiDictator n i) ≠ true} ≤
      (2 ^ μ.depth - 1) * (2 * Nat.sqrt n) :=
    (card_le_card hsub).trans ((card_caught_truncatedAntiDictator_le t.allQueries).trans
      (Nat.mul_le_mul_right _ ((Nat.sub_le _ 1).trans hcard)))
  have hcast : (#{i : Fin n | t.eval (truncatedAntiDictator n i) ≠ true} : ℝ) ≤
      (((2 ^ μ.depth - 1) * (2 * Nat.sqrt n) : ℕ) : ℝ) := by exact_mod_cast hnat
  cast_linarith [hcast]

/-- **FLNRS (2002) adaptive one-sided monotonicity testing lower bound**
([Fischer et al., Section 1 and Section 7, Theorem
19][FischerLehmanNewmanRaskhodnikovaRubinfeldSamorodnitsky2002]):
for every `n ≥ 16`, any adaptive one-sided `RandomizedDecisionTree` on `BitString n` that accepts
every monotone function with error `0` and rejects every `(1 / 6)`-far function with probability at
least `δ` satisfies `δ * n ≤ 2 * √n * (2 ^ μ.depth - 1)`. -/
theorem flnrs_adaptive_randomizedDecisionTree_lower {n : ℕ} (hn : 16 ≤ n)
    (μ : RandomizedDecisionTree (BitString n) Bool) {δ : ℝ}
    (hcomplete : ∀ g : BitString n → Bool, Monotone g → μ.errorProb (fun _ => true) g = 0)
    (hsound : ∀ f : BitString n → Bool, (1 / 6 : ℝ) ≤ relDistMonotone f →
      δ ≤ μ.errorProb (fun _ => true) f) :
    δ * (n : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) * ((2 ^ μ.depth - 1 : ℕ) : ℝ) := by
  classical
  obtain ⟨t, ht, hcount⟩ := Probability.exists_mem_support_le_card_filter μ univ
    (fun t i => t.eval (truncatedAntiDictator n i) ≠ true) (ε := 1 - δ) fun i _ => by
      have hsound' := hsound _ (one_div_six_le_relDistMonotone_truncatedAntiDictator hn i)
      rw [le_sub_comm]
      refine hsound'.trans (le_sub_iff_add_le.mpr ?_)
      rw [RandomizedDecisionTree.errorProb, Convexity.StdSimplex.errorProb,
        Convexity.StdSimplex.errorProb, Finsupp.sum, Finsupp.sum, ← sum_add_distrib, ← μ.total]
      exact (sum_congr rfl fun t _ => by split_ifs <;> simp_all).le
  rw [card_univ, Fintype.card_fin, sub_sub_cancel, mul_comm] at hcount
  exact hcount.trans (card_rdt_reject_truncatedAntiDictator_le μ hcomplete ht)

/-- Standard `1 / 3`-error adaptive one-sided monotonicity testing lower bound (`n ≥ 16`,
[Fischer et al., Section 1 and Section 7, Theorem
19][FischerLehmanNewmanRaskhodnikovaRubinfeldSamorodnitsky2002]):
`n ≤ 3 * √n * 2 ^ μ.depth`, hence `Nat.clog 2 (Nat.sqrt n / 3) ≤ μ.depth` (`Ω(log n)`). -/
theorem flnrs_adaptive_one_third {n : ℕ} (hn : 16 ≤ n)
    (μ : RandomizedDecisionTree (BitString n) Bool)
    (hcomplete : ∀ g : BitString n → Bool, Monotone g → μ.errorProb (fun _ => true) g = 0)
    (hsound : ∀ f : BitString n → Bool, (1 / 6 : ℝ) ≤ relDistMonotone f →
      (2 / 3 : ℝ) ≤ μ.errorProb (fun _ => true) f) :
    n ≤ 3 * Nat.sqrt n * 2 ^ μ.depth ∧ Nat.clog 2 (Nat.sqrt n / 3) ≤ μ.depth := by
  have h := flnrs_adaptive_randomizedDecisionTree_lower hn μ hcomplete hsound
  have hreal : (n : ℝ) ≤ 3 * (Nat.sqrt n : ℝ) * (2 ^ μ.depth : ℝ) := by
    cast_nlinarith [Nat.sub_le (2 ^ μ.depth) 1]
  have hnat : n ≤ 3 * Nat.sqrt n * 2 ^ μ.depth := by exact_mod_cast hreal
  refine ⟨hnat, Nat.clog_le_of_le_pow ?_⟩
  have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hpos : 0 < Nat.sqrt n := by
    rw [Nat.sqrt_pos]
    omega
  have h3 : Nat.sqrt n / 3 * 3 ≤ Nat.sqrt n := Nat.div_mul_le_self _ 3
  have hmul : Nat.sqrt n * (Nat.sqrt n / 3) ≤ Nat.sqrt n * 2 ^ μ.depth := by nlinarith
  exact Nat.le_of_mul_le_mul_left hmul hpos

end BitString

end Cslib
