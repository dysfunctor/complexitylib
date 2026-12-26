/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Mechanism.Approximation.RelatedSchedulingApprox.LowerBound
import CslibFrontier.Foundations.Data.Finset.OrderedFilter
import CslibFrontier.GameTheory.Mechanism.Approximation.RelatedSchedulingApprox.FractionalRounding
import Mathlib.Tactic.Positivity

/-!
# Andelman–Azar–Sorani Deterministic `5`-Approximation (NRTV Ch. 12, Def. 12.9–Thm. 12.11)

Formalizes Definition 12.9, Observation 1, Lemma 12.10, and Theorem 12.11 of [Lavi2007]
(pp. 308–309): virtual-speed rounding (`aasExponent`, `aasVirtualSpeedFrom`), greedy prefix
assignment (`prefixSumNat`, `aasNextEnd`, `aasEndIdx`, `aasAssignSorted`), the deterministic
`5`-approximation (`aasAlloc`, `aasWork`), unit-cost antitonicity (`aasWork_isAntitoneWork`),
compactly supported integrable work tails, and the DSIC / IR mechanism `aasMechanism`.

## Main definitions

* `Cslib.GameTheory.Mechanism.RelatedScheduling.aasExponent`, `aasVirtualSpeedFrom`,
  `prefixSumNat`, `aasNextEnd`, `aasEndIdx`, `aasAssignSorted`, `aasAllocFrom`, `aasAlloc`,
  `aasWork`, `aasMechanism`.

## Main results

* `aasExponent_spec`, `aasExponent_min`, `aasExponent_eq_iff`, `aasNextEnd_eq_iff`,
  `aasAssignSorted_eq_iff_lt`, `aasAssignSorted_eq_last_of_le`: virtual-speed and greedy cutoff
  characterizations.
* `relatedMakespan_aasAlloc_le_makespanLBOf`, `relatedMakespan_aasAlloc_le`,
  `aasWork_isAntitoneWork`, `aasWork_eq_zero_of_large_cost`, `aasWork_hasIntegrableTail`,
  `aasMechanism_isDSIC`, `aasMechanism_isIR`: **Lemma 12.10** and **Theorem 12.11** ([Lavi2007],
  pp. 308–309).
-/

open Finset

public section

namespace Cslib.GameTheory.Mechanism.RelatedScheduling

/-! ### Virtual Speeds (`d₁ = (8/5) s₁`, `d_i = s₁ / (5/2)^k ≤ s_i`) -/

section AASVirtualSpeeds

private theorem exists_aas_exp (sMax : ℝ) {si : ℝ} (hsi : 0 < si) :
    ∃ k : ℕ, 1 ≤ k ∧ sMax / (5 / 2 : ℝ) ^ k ≤ si := by
  obtain ⟨k', hk'⟩ := exists_nat_gt (sMax / si)
  refine ⟨max 1 k', le_max_left 1 k', (div_le_iff₀ (by positivity)).2 ?_⟩
  have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 3 / 2) (max 1 k')
  norm_num at hbern
  linarith [(div_lt_iff₀ hsi).1 hk',
    mul_le_mul_of_nonneg_left (by linarith [le_max_right (1 : ℝ) (k' : ℝ)] :
      (k' : ℝ) ≤ (5 / 2 : ℝ) ^ max 1 k') hsi.le]

/-- Minimal integer exponent `k ≥ 1` such that `sMax / (5 / 2) ^ k ≤ si` (defaulting to `1` when
`sMax ≤ 0` or `si ≤ 0`). -/
noncomputable def aasExponent (sMax si : ℝ) : ℕ :=
  open Classical in
  if h : 0 < sMax ∧ 0 < si then Nat.find (exists_aas_exp sMax h.2) else 1

/-- For positive speeds `sMax, si > 0`, `aasExponent sMax si` is at least `1` and satisfies
`sMax / (5 / 2) ^ (aasExponent sMax si) ≤ si`. -/
theorem aasExponent_spec {sMax si : ℝ} (hMax : 0 < sMax) (hsi : 0 < si) :
    1 ≤ aasExponent sMax si ∧ sMax / (5 / 2 : ℝ) ^ (aasExponent sMax si) ≤ si := by
  classical
  simp only [aasExponent, hMax, hsi, and_self, ↓reduceDIte]
  exact Nat.find_spec (exists_aas_exp sMax hsi)

/-- Minimality of `aasExponent sMax si`: any `k ≥ 1` with `sMax / (5 / 2) ^ k ≤ si` satisfies
`aasExponent sMax si ≤ k`. -/
theorem aasExponent_min {sMax si : ℝ} (hMax : 0 < sMax) (hsi : 0 < si) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : sMax / (5 / 2 : ℝ) ^ k ≤ si) : aasExponent sMax si ≤ k := by
  classical
  simp only [aasExponent, hMax, hsi, and_self, ↓reduceDIte]
  exact Nat.find_min' (exists_aas_exp sMax hsi) ⟨hk1, hk⟩

private theorem aasExponent_eq_one_of_ge {sMax si : ℝ} (hMax : 0 < sMax) (hsi : 0 < si)
    (hge : (2 / 5 : ℝ) * sMax ≤ si) : aasExponent sMax si = 1 :=
  le_antisymm (aasExponent_min hMax hsi le_rfl (by
    rw [pow_one]
    linarith)) (aasExponent_spec hMax hsi).1

/-- Exact characterization of `aasExponent sMax si = k` for positive speeds `sMax, si > 0`. -/
theorem aasExponent_eq_iff {sMax si : ℝ} (hMax : 0 < sMax) (hsi : 0 < si) {k : ℕ} :
    aasExponent sMax si = k ↔
      1 ≤ k ∧ sMax / (5 / 2 : ℝ) ^ k ≤ si ∧
        (1 < k → si < sMax / (5 / 2 : ℝ) ^ (k - 1)) :=
  ⟨fun h => h ▸ ⟨(aasExponent_spec hMax hsi).1, (aasExponent_spec hMax hsi).2,
      fun hgt => by_contra fun hle => by
        have := aasExponent_min hMax hsi (by omega) (not_lt.1 hle)
        omega⟩,
    fun ⟨hk1, hle, hprev⟩ => le_antisymm (aasExponent_min hMax hsi hk1 hle) (not_lt.1 fun hlt => by
      linarith [div_le_div_of_nonneg_left hMax.le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5 / 2)
            (by omega : aasExponent sMax si ≤ k - 1)),
        hprev (lt_of_le_of_lt (aasExponent_spec hMax hsi).1 hlt), (aasExponent_spec hMax hsi).2])⟩

private theorem two_fifths_mul_le_virtual {sMax si : ℝ} (hMax : 0 < sMax) (hsi : 0 < si)
    (hle : si ≤ sMax) : (2 / 5 : ℝ) * si ≤ sMax / (5 / 2 : ℝ) ^ (aasExponent sMax si) := by
  obtain ⟨hk1, _, hprev⟩ := (aasExponent_eq_iff hMax hsi).1 rfl
  rcases hk1.eq_or_lt with hk1' | hgt
  · rw [← hk1', pow_one]
    linarith
  · rw [← Nat.sub_add_cancel hk1, pow_succ, div_mul_eq_div_div]
    linarith [hprev hgt]

variable {M : Type*} [DecidableEq M]

/-- Virtual speed vector `d` of Definition 12.9 (p. 308) with designated fastest machine `i₀`:
`d i₀ = (8 / 5) * s i₀`, and for `i ≠ i₀`, `d i = s i₀ / (5 / 2)^k` where `k ≥ 1` is minimal with
`d i ≤ s i`. -/
@[expose] noncomputable def aasVirtualSpeedFrom (i₀ : M) (s : M → ℝ) (i : M) : ℝ :=
  if i = i₀ then (8 / 5 : ℝ) * s i₀ else s i₀ / (5 / 2 : ℝ) ^ (aasExponent (s i₀) (s i))

private theorem aasVirtualSpeedFrom_self (i₀ : M) (s : M → ℝ) :
    aasVirtualSpeedFrom i₀ s i₀ = (8 / 5 : ℝ) * s i₀ := by
  simp [aasVirtualSpeedFrom]

private theorem aasVirtualSpeedFrom_pos {i₀ : M} {s : M → ℝ} (hs : ∀ m, 0 < s m) (i : M) :
    0 < aasVirtualSpeedFrom i₀ s i := by
  unfold aasVirtualSpeedFrom
  split_ifs
  exacts [mul_pos (by norm_num) (hs i₀), div_pos (hs i₀) (by positivity)]

private theorem aasVirtualSpeedFrom_le_of_ne {i₀ : M} {s : M → ℝ} (hs : ∀ m, 0 < s m)
    {i : M} (hne : i ≠ i₀) : aasVirtualSpeedFrom i₀ s i ≤ s i :=
  (ite_eq_right hne).trans_le (aasExponent_spec (hs i₀) (hs i)).2

private theorem two_fifths_mul_le_aasVirtualSpeedFrom {i₀ : M} {s : M → ℝ} (hs : ∀ m, 0 < s m)
    (hmax : ∀ m, s m ≤ s i₀) (i : M) :
    (2 / 5 : ℝ) * s i ≤ aasVirtualSpeedFrom i₀ s i :=
  (eq_or_ne i i₀).elim
    (fun h => by
      simp only [h, aasVirtualSpeedFrom_self]
      linarith [hs i₀])
    fun hne => by
      simp only [aasVirtualSpeedFrom, hne, ↓reduceIte]
      exact two_fifths_mul_le_virtual (hs i₀) (hs i) (hmax i)

private theorem aasVirtualSpeedFrom_le_quarter_self {i₀ : M} {s : M → ℝ} (hs : ∀ m, 0 < s m)
    {i : M} (hne : i ≠ i₀) :
    aasVirtualSpeedFrom i₀ s i ≤ (1 / 4 : ℝ) * aasVirtualSpeedFrom i₀ s i₀ := by
  simp only [aasVirtualSpeedFrom, hne, ↓reduceIte]
  linarith [pow_one (5 / 2 : ℝ) ▸ div_le_div_of_nonneg_left (hs i₀).le (by norm_num)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5 / 2) (aasExponent_spec (hs i₀) (hs i)).1)]

private theorem descOrderEquiv_aasVirtualSpeedFrom_zero {M : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] {i₀ : M} {s : M → ℝ} (hs : ∀ m, 0 < s m) :
    descOrderEquiv (aasVirtualSpeedFrom i₀ s) ⟨0, Fintype.card_pos⟩ = i₀ :=
  by_contra fun hne => by
    linarith [descOrderEquiv_zero_max (aasVirtualSpeedFrom i₀ s) i₀,
      aasVirtualSpeedFrom_le_quarter_self hs hne, aasVirtualSpeedFrom_pos (i₀ := i₀) hs i₀]

private theorem descOrderEquiv_aasVirtualSpeedFrom_symm_self {M : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] {i₀ : M} {s : M → ℝ} (hs : ∀ m, 0 < s m) :
    (descOrderEquiv (aasVirtualSpeedFrom i₀ s)).symm i₀ = ⟨0, Fintype.card_pos⟩ :=
  (Equiv.symm_apply_eq _).mpr (descOrderEquiv_aasVirtualSpeedFrom_zero hs).symm

private theorem aasVirtualSpeedFrom_update_ne_cases {i₀ : M} {s : M → ℝ} (hs : ∀ m, 0 < s m)
    {i : M} (hne : i ≠ i₀) {x : ℝ} (hx : 0 < x) (hxle : x ≤ s i) :
    let d := aasVirtualSpeedFrom i₀ s
    let d' := aasVirtualSpeedFrom i₀ (Function.update s i x)
    (∀ m ≠ i, d' m = d m) ∧ (d' i = d i ∨ d' i ≤ (2 / 5 : ℝ) * d i) := by
  have hs'0 : Function.update s i x i₀ = s i₀ := Function.update_of_ne hne.symm _ _
  refine ⟨fun m hm => by simp only [aasVirtualSpeedFrom, hs'0, Function.update_of_ne hm], ?_⟩
  simp only [aasVirtualSpeedFrom, hne, ↓reduceIte, hs'0, Function.update_self]
  refine (aasExponent_min (hs i₀) (hs i) (aasExponent_spec (hs i₀) hx).1
      ((aasExponent_spec (hs i₀) hx).2.trans hxle)).eq_or_lt.imp (fun h => by rw [h]) fun hlt => ?_
  have h1 := div_le_div_of_nonneg_left (hs i₀).le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5 / 2) hlt)
  rw [pow_succ, div_mul_eq_div_div] at h1
  linarith

private theorem aasVirtualSpeedFrom_update_fastest_ge {i₀ : M} {s : M → ℝ} (hs : ∀ m, 0 < s m)
    {x : ℝ} (hx : 0 < x) (hxle : x ≤ s i₀) :
    let γ := x / s i₀
    aasVirtualSpeedFrom i₀ (Function.update s i₀ x) i₀ = γ * aasVirtualSpeedFrom i₀ s i₀ ∧
      ∀ m, γ * aasVirtualSpeedFrom i₀ s m ≤ aasVirtualSpeedFrom i₀ (Function.update s i₀ x) m := by
  have hself : aasVirtualSpeedFrom i₀ (Function.update s i₀ x) i₀ =
      x / s i₀ * aasVirtualSpeedFrom i₀ s i₀ := by
    simp only [aasVirtualSpeedFrom_self, Function.update_self]
    rw [mul_left_comm, div_mul_cancel₀ _ (hs i₀).ne']
  refine ⟨hself, fun m => (eq_or_ne m i₀).elim (fun h => h ▸ hself.ge) fun hne => ?_⟩
  simp only [aasVirtualSpeedFrom, hne, ↓reduceIte, Function.update_self, Function.update_of_ne hne]
  have hEq : x / s i₀ * (s i₀ / (5 / 2 : ℝ) ^ aasExponent (s i₀) (s m)) =
      x / (5 / 2 : ℝ) ^ aasExponent (s i₀) (s m) := by
    rw [div_mul_div_comm, mul_comm x, mul_div_mul_left _ _ (hs i₀).ne']
  exact hEq.trans_le <| div_le_div_of_nonneg_left hx.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (aasExponent_min hx (hs m) (aasExponent_spec (hs i₀) (hs m)).1
      (hEq ▸ (mul_le_of_le_one_left (div_nonneg (hs i₀).le (by positivity))
        ((div_le_one (hs i₀)).2 hxle)).trans (aasExponent_spec (hs i₀) (hs m)).2)))

private theorem aasVirtualSpeedFrom_swap {i₁ i₂ : M} {s : M → ℝ} (heq : s i₁ = s i₂) (m : M) :
    aasVirtualSpeedFrom i₂ s m = aasVirtualSpeedFrom i₁ s (Equiv.swap i₁ i₂ m) := by
  simp only [aasVirtualSpeedFrom, Equiv.swap_apply_def]
  split_ifs <;> simp_all

end AASVirtualSpeeds

/-! ### Greedy Prefix Assignment (Definition 12.9 step (iii)) -/

section GreedyPrefix

variable {m n : ℕ}

/-- Sum of the first `e` sorted job weights `∑ j : Fin n with j.val < e, p j`. -/
@[expose] def prefixSumNat (p : Fin n → ℝ) (e : ℕ) : ℝ :=
  ∑ j : Fin n with j.val < e, p j

@[local simp]
private theorem prefixSumNat_zero (p : Fin n → ℝ) : prefixSumNat p 0 = 0 := by
  simp [prefixSumNat]

private theorem prefixSumNat_ge_n (p : Fin n → ℝ) {e : ℕ} (he : n ≤ e) :
    prefixSumNat p e = ∑ j : Fin n, p j :=
  Finset.sum_congr (Finset.filter_true_of_mem fun j _ => j.isLt.trans_le he) fun _ _ => rfl

private theorem prefixSumNat_mono {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    prefixSumNat p e₁ ≤ prefixSumNat p e₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 h⟩)
    fun j _ _ => hp j

/-- Stepping `prefixSumNat p` from `e` to `e + 1` adds `p ⟨e, he⟩`. -/
theorem prefixSumNat_succ (p : Fin n → ℝ) {e : ℕ} (he : e < n) :
    prefixSumNat p (e + 1) = prefixSumNat p e + p ⟨e, he⟩ := by
  rw [prefixSumNat, prefixSumNat, Finset.filter_fin_lt_succ he, Finset.sum_insert (by simp),
    add_comm]

private theorem prefixSumNat_eq_jobPrefix (p : Fin n → ℝ) (j : Fin n) :
    prefixSumNat p (j.val + 1) = jobPrefix p j :=
  Finset.sum_congr (Finset.filter_congr fun _ _ => Nat.lt_succ_iff) fun _ _ => rfl

private theorem prefixSumNat_sub_eq_filter (p : Fin n → ℝ) {a b : ℕ} (hab : a ≤ b) :
    prefixSumNat p b - prefixSumNat p a =
      ∑ j : Fin n with a ≤ j.val ∧ j.val < b, p j := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun j : Fin n => j.val < b) (fun j : Fin n => j.val < a) p
  simp only [Finset.filter_filter,
    show ∀ j : Fin n, (j.val < b ∧ j.val < a) ↔ j.val < a from fun _ => by omega,
    show ∀ j : Fin n, (j.val < b ∧ ¬ j.val < a) ↔ (a ≤ j.val ∧ j.val < b) from
      fun _ => by omega] at hsplit
  dsimp only [prefixSumNat]
  linarith

private theorem exists_aasNextEnd (p : Fin n → ℝ) (start : ℕ) (target : ℝ) :
    ∃ e : ℕ, e = n ∨ (start ≤ e ∧ e ≤ n ∧ target ≤ prefixSumNat p e - prefixSumNat p start) :=
  ⟨n, Or.inl rfl⟩

/-- Smallest cutoff `e ∈ [start, n]` achieving work at least `target` from `start` (or `n` if the
remaining jobs total less than `target`). -/
noncomputable def aasNextEnd (p : Fin n → ℝ) (start : ℕ) (target : ℝ) : ℕ :=
  open Classical in Nat.find (exists_aasNextEnd p start target)

/-- `aasNextEnd` never exceeds `n`. -/
theorem aasNextEnd_le_n (p : Fin n → ℝ) (start : ℕ) (target : ℝ) :
    aasNextEnd p start target ≤ n := by
  classical
  exact (Nat.find_spec (exists_aasNextEnd p start target)).elim le_of_eq fun h => h.2.1

/-- For `start ≤ n`, `aasNextEnd p start target` is at least `start`. -/
theorem start_le_aasNextEnd (p : Fin n → ℝ) {start : ℕ} (hstart : start ≤ n)
    (target : ℝ) : start ≤ aasNextEnd p start target := by
  classical
  dsimp only [aasNextEnd]
  exact (Nat.find_spec (exists_aasNextEnd p start target)).elim
    (fun h => h.symm ▸ hstart) fun h => h.1

private theorem target_le_of_aasNextEnd_lt (p : Fin n → ℝ) {start : ℕ} {target : ℝ}
    (hlt : aasNextEnd p start target < n) :
    target ≤ prefixSumNat p (aasNextEnd p start target) - prefixSumNat p start := by
  classical
  exact (Nat.find_spec (exists_aasNextEnd p start target)).elim
    (fun h => absurd h hlt.ne) fun h => h.2.2

private theorem lt_target_of_lt_aasNextEnd (p : Fin n → ℝ) {start : ℕ} {target : ℝ}
    {e : ℕ} (hse : start ≤ e) (he : e < aasNextEnd p start target) :
    prefixSumNat p e - prefixSumNat p start < target := by
  classical
  exact not_le.mp fun hge => Nat.find_min (exists_aasNextEnd p start target) he
    (Or.inr ⟨hse, (lt_of_lt_of_le he (aasNextEnd_le_n p start target)).le, hge⟩)

private theorem aasNextEnd_le_of_target {p : Fin n → ℝ} {start e : ℕ} {target : ℝ}
    (hse : start ≤ e) (hen : e ≤ n) (ht : target ≤ prefixSumNat p e - prefixSumNat p start) :
    aasNextEnd p start target ≤ e := by
  classical
  exact Nat.find_min' (exists_aasNextEnd p start target) (Or.inr ⟨hse, hen, ht⟩)

/-- Exact characterization of `aasNextEnd p start target = e` for `start ≤ e ≤ n`. -/
theorem aasNextEnd_eq_iff (p : Fin n → ℝ) {start e : ℕ} (hse : start ≤ e) (hen : e ≤ n)
    (target : ℝ) :
    aasNextEnd p start target = e ↔
      (∀ e' : ℕ, start ≤ e' → e' < e → prefixSumNat p e' - prefixSumNat p start < target) ∧
        (e = n ∨ target ≤ prefixSumNat p e - prefixSumNat p start) := by
  refine ⟨fun h => h ▸ ⟨fun _ => lt_target_of_lt_aasNextEnd p,
      (aasNextEnd_le_n p start target).eq_or_lt.imp id (target_le_of_aasNextEnd_lt p)⟩,
    fun ⟨hlt, hge⟩ => le_antisymm
      (hge.elim (fun h => h ▸ aasNextEnd_le_n p start target) (aasNextEnd_le_of_target hse hen))
      (not_lt.mp fun hlt_nat => ?_)⟩
  linarith [target_le_of_aasNextEnd_lt p (lt_of_lt_of_le hlt_nat hen),
    hlt _ (start_le_aasNextEnd p (hse.trans hen) target) hlt_nat]

/-- Cumulative job cutoff after the first `r` sorted machines under capacity targets `cap`
([Lavi2007], Definition 12.9 step (iii), p. 308). -/
@[expose] noncomputable def aasEndIdx (p : Fin n → ℝ) (cap : Fin m → ℝ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => if h : r < m then aasNextEnd p (aasEndIdx p cap r) (cap ⟨r, h⟩) else n

@[local simp]
private theorem aasEndIdx_zero (p : Fin n → ℝ) (cap : Fin m → ℝ) : aasEndIdx p cap 0 = 0 := rfl

/-- Every cumulative cutoff `aasEndIdx p cap r` is at most `n`. -/
theorem aasEndIdx_le_n (p : Fin n → ℝ) (cap : Fin m → ℝ) : ∀ r : ℕ, aasEndIdx p cap r ≤ n
  | 0 => Nat.zero_le n
  | _ + 1 => by
    dsimp only [aasEndIdx]
    split_ifs
    exacts [aasNextEnd_le_n .., le_rfl]

/-- `aasEndIdx p cap` is monotone nondecreasing in the machine prefix count `r`. -/
theorem aasEndIdx_mono (p : Fin n → ℝ) (cap : Fin m → ℝ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    aasEndIdx p cap r₁ ≤ aasEndIdx p cap r₂ :=
  monotone_nat_of_le_succ (f := aasEndIdx p cap) (fun k => by
    dsimp only [aasEndIdx]
    split_ifs
    exacts [start_le_aasNextEnd p (aasEndIdx_le_n p cap k) _, aasEndIdx_le_n p cap k]) h

private theorem aasEndIdx_mono_of_cap_le {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {cap₁ cap₂ : Fin m → ℝ} {r : ℕ} (hr : r ≤ m)
    (hcap : ∀ l : Fin m, l.val < r → cap₁ l ≤ cap₂ l) :
    aasEndIdx p cap₁ r ≤ aasEndIdx p cap₂ r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    have hrm : r < m := hr
    have hprev := ih (by omega) fun l hl => hcap l (Nat.lt_succ_of_lt hl)
    simp only [aasEndIdx, hrm, ↓reduceDIte]
    exact (aasNextEnd_le_n p (aasEndIdx p cap₂ r) (cap₂ ⟨r, hrm⟩)).eq_or_lt.elim
      (fun heq => heq.symm ▸ aasNextEnd_le_n ..) fun hlt_n =>
        aasNextEnd_le_of_target
          (hprev.trans (start_le_aasNextEnd p (aasEndIdx_le_n p cap₂ r) _)) hlt_n.le
          (by linarith [target_le_of_aasNextEnd_lt p hlt_n, prefixSumNat_mono hp hprev,
            hcap ⟨r, hrm⟩ (Nat.lt_succ_self r)])

private theorem sum_cap_le_prefixSumNat_aasEndIdx {p : Fin n → ℝ} (cap : Fin m → ℝ) {r : ℕ}
    (hr : r ≤ m) (hlt : aasEndIdx p cap r < n) :
    (∑ l : Fin m with l.val < r, cap l) ≤ prefixSumNat p (aasEndIdx p cap r) := by
  induction r with
  | zero => simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, aasEndIdx_zero,
      prefixSumNat_zero, le_rfl]
  | succ r ih =>
    have hrm : r < m := hr
    have hih := ih (by omega) (lt_of_le_of_lt (aasEndIdx_mono p cap (Nat.le_succ r)) hlt)
    simp only [aasEndIdx, hrm, ↓reduceDIte] at hlt ⊢
    rw [Finset.filter_fin_lt_succ hrm, Finset.sum_insert (by simp only [Finset.mem_filter,
      lt_self_iff_false, and_false, not_false_eq_true])]
    linarith [target_le_of_aasNextEnd_lt p hlt]

/-- Sorted greedy assignment of Definition 12.9 step (iii) (p. 308): assigns job `j` to the first
sorted machine `r` with `j.val < aasEndIdx p cap (r.val + 1)` (or the last machine if `j` is a
zero-weight trailing job with `aasEndIdx p cap m ≤ j.val`). -/
@[expose] noncomputable def aasAssignSorted [NeZero m] (p : Fin n → ℝ) (cap : Fin m → ℝ)
    (j : Fin n) : Fin m :=
  open Classical in
  if h : (Finset.univ.filter fun r : Fin m => j.val < aasEndIdx p cap (r.val + 1)).Nonempty then
    (Finset.univ.filter fun r : Fin m => j.val < aasEndIdx p cap (r.val + 1)).min' h
  else ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩

/-- Characterization of `aasAssignSorted p cap j = r` for jobs within `aasEndIdx p cap m`. -/
theorem aasAssignSorted_eq_iff_lt [NeZero m] (p : Fin n → ℝ) (cap : Fin m → ℝ)
    {j : Fin n} (hj : j.val < aasEndIdx p cap m) (r : Fin m) :
    aasAssignSorted p cap j = r ↔
      aasEndIdx p cap r.val ≤ j.val ∧ j.val < aasEndIdx p cap (r.val + 1) := by
  classical
  unfold aasAssignSorted
  set S : Finset (Fin m) := Finset.univ.filter fun l : Fin m => j.val < aasEndIdx p cap (l.val + 1)
  have hS_ne : S.Nonempty := ⟨⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne m))] using hj⟩⟩
  simp only [hS_ne, ↓reduceDIte]
  exact ⟨fun heq => ⟨not_lt.1 fun hlt => (Nat.eq_zero_or_pos r.val).elim
      (fun h0 => Nat.not_lt_zero _ (h0 ▸ hlt)) fun hpos =>
        let r' : Fin m := ⟨r.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩
        (Nat.sub_lt hpos zero_lt_one).not_ge <| Fin.le_def.1 <| heq.symm.le.trans <|
          Finset.min'_le S r'
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.sub_add_cancel hpos ▸ hlt⟩),
      (Finset.mem_filter.1 (heq ▸ S.min'_mem hS_ne : r ∈ Finset.univ.filter _)).2⟩,
    fun ⟨hlo, hhi⟩ => le_antisymm
      (Finset.min'_le S r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hhi⟩)) (not_lt.1 fun hlt => by
        have := (Finset.mem_filter.1 (Finset.min'_mem S hS_ne)).2
        have := aasEndIdx_mono p cap (show (S.min' hS_ne).val + 1 ≤ r.val from hlt)
        omega)⟩

/-- A trailing job `j` with `aasEndIdx p cap m ≤ j.val` is placed on the last sorted machine
`m - 1`. -/
theorem aasAssignSorted_eq_last_of_le [NeZero m] (p : Fin n → ℝ) (cap : Fin m → ℝ)
    {j : Fin n} (hj : aasEndIdx p cap m ≤ j.val) :
    aasAssignSorted p cap j = ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ :=
  dite_eq_right fun ⟨r, hr⟩ => ((Finset.mem_filter.1 hr).2.trans_le
    (aasEndIdx_mono p cap r.isLt)).not_ge hj

private theorem aasWorkSorted_eq [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {cap : Fin m → ℝ} (hcov : ∑ j : Fin n, p j ≤ ∑ r : Fin m, cap r) (r : Fin m) :
    (∑ j : Fin n with aasAssignSorted p cap j = r, p j) =
      prefixSumNat p (aasEndIdx p cap (r.val + 1)) - prefixSumNat p (aasEndIdx p cap r.val) := by
  have hzero_tail (j : Fin n) (hj : aasEndIdx p cap m ≤ j.val) : p j = 0 := by
    have hsum_le := sum_cap_le_prefixSumNat_aasEndIdx cap le_rfl (lt_of_le_of_lt hj j.isLt)
    rw [Finset.filter_true_of_mem fun l _ => l.isLt] at hsum_le
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin n => k.val < aasEndIdx p cap m) p
    simp_rw [not_lt] at hsplit
    exact (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ.filter fun k : Fin n => aasEndIdx p cap m ≤ k.val) fun k _ => hp k).1
      (le_antisymm (by
          linarith [show prefixSumNat p (aasEndIdx p cap m) =
            ∑ k : Fin n with k.val < aasEndIdx p cap m, p k from rfl])
        (Finset.sum_nonneg fun k _ => hp k)) j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
  rw [prefixSumNat_sub_eq_filter p (aasEndIdx_mono p cap (Nat.le_succ r.val))]
  refine (Finset.sum_subset (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ j,
      (aasAssignSorted_eq_iff_lt p cap
        (lt_of_lt_of_le (Finset.mem_filter.1 hj).2.2 (aasEndIdx_mono p cap r.isLt)) r).2
        (Finset.mem_filter.1 hj).2⟩)
    fun j hj1 hj2 => (lt_or_ge j.val (aasEndIdx p cap m)).elim
      (fun hlt_m => (hj2 (Finset.mem_filter.2 ⟨Finset.mem_univ j,
        (aasAssignSorted_eq_iff_lt p cap hlt_m r).1 (Finset.mem_filter.1 hj1).2⟩)).elim)
      (hzero_tail j)).symm

private theorem speedPrefix_zero [NeZero m] (d : Fin m → ℝ) :
    speedPrefix d ⟨0, NeZero.pos m⟩ = d ⟨0, NeZero.pos m⟩ := by
  rw [speedPrefix_eq_speedBefore_add]
  simp [speedBefore]

private theorem aasWorkSorted_upper_bound [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {d : Fin m → ℝ} (hd : ∀ r, 0 < d r) (hd_anti : Antitone d)
    (hgap : ∀ r : Fin m, 0 < r.val → d r ≤ (1 / 4 : ℝ) * d ⟨0, NeZero.pos m⟩) (r : Fin m) :
    let T := makespanLB p d
    let cap : Fin m → ℝ := fun l => T * d l
    (r.val = 0 → (∑ j : Fin n with aasAssignSorted p cap j = r, p j) ≤ (5 / 4 : ℝ) * cap r) ∧
      (0 < r.val → (∑ j : Fin n with aasAssignSorted p cap j = r, p j) ≤ 2 * cap r) := by
  intro T cap
  have hT := makespanLB_nonneg hp hd
  rw [aasWorkSorted_eq hp (by
    simpa only [cap, Finset.mul_sum] using sum_jobs_le_makespanLB_mul_sum_speeds hp hd) r]
  set e0 := aasEndIdx p cap r.val
  set e1 := aasEndIdx p cap (r.val + 1)
  have hcap_nonneg : 0 ≤ cap r := mul_nonneg hT (hd r).le
  rcases (show e0 ≤ e1 from aasEndIdx_mono p cap (Nat.le_succ r.val)).eq_or_lt with heq | hlt
  · rw [heq, sub_self]
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  have he1_le_n := aasEndIdx_le_n p cap (r.val + 1)
  let jLast : Fin n := ⟨e1 - 1, by omega⟩
  have he1_eq : e1 = jLast.val + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hprev_lt : prefixSumNat p jLast.val - prefixSumNat p e0 < cap r :=
    lt_target_of_lt_aasNextEnd p (Nat.le_sub_one_of_lt hlt) (by
      simpa only [e1, aasEndIdx, r.isLt, ↓reduceDIte, jLast] using
        Nat.sub_lt (Nat.zero_lt_of_lt hlt) zero_lt_one)
  rw [he1_eq, prefixSumNat_succ p jLast.isLt, add_sub_right_comm]
  obtain ⟨ij, hij_p, hij_pref⟩ := exists_jobLB_minimizer p d jLast
  have hB_le := (div_le_iff₀ (speedPrefix_pos hd ij)).1 hij_pref
  refine ⟨fun hr0 => by
      obtain rfl : r = ⟨0, NeZero.pos m⟩ := Fin.ext hr0
      by_cases hover : prefixSumNat p e1 ≤ cap ⟨0, NeZero.pos m⟩
      · linarith [show prefixSumNat p e0 = 0 by simp only [e0, aasEndIdx_zero, prefixSumNat_zero],
          he1_eq ▸ prefixSumNat_succ p jLast.isLt]
      · dsimp only [cap]
        linarith [(div_le_iff₀ (hd ij)).1 hij_p, mul_le_mul_of_nonneg_left
          (hgap ij (Nat.pos_of_ne_zero fun hij0 => hover (by
            simpa only [show ij = ⟨0, NeZero.pos m⟩ from Fin.ext hij0, speedPrefix_zero,
              ← prefixSumNat_eq_jobPrefix, ← he1_eq] using hB_le))) hT],
    fun _ => (hp jLast).eq_or_lt.elim (fun hp0 => by linarith) fun hp_pos => by
      have hsum_before : T * speedBefore d r ≤ prefixSumNat p e0 := by
        simpa only [cap, speedBefore, Finset.mul_sum, Fin.lt_def] using
          sum_cap_le_prefixSumNat_aasEndIdx cap r.isLt.le (lt_of_lt_of_le hlt he1_le_n)
      have hB_gt : T * speedBefore d r < jobPrefix p jLast := by
        rw [← prefixSumNat_eq_jobPrefix, prefixSumNat_succ p jLast.isLt]
        linarith [prefixSumNat_mono hp (Nat.le_sub_one_of_lt hlt)]
      linarith [((div_le_iff₀ (hd ij)).1 hij_p).trans
        (mul_le_mul_of_nonneg_left (hd_anti (not_lt.1 fun hlt_ij => by
          linarith [mul_le_mul_of_nonneg_left
            (speedPrefix_le_speedBefore_of_lt (fun l => (hd l).le) hlt_ij) hT])) hT)]⟩

end GreedyPrefix

/-! ### Observation 1, Approximation (`5`), Monotonicity (Lem. 12.10), and Theorem 12.11 -/

section NonemptyAAS

variable {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M] [Fintype J] [LinearOrder J]

private noncomputable def aasCap (w : J → ℝ) (i₀ : M) (s : M → ℝ) :
    Fin (Fintype.card M) → ℝ :=
  haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let d := aasVirtualSpeedFrom i₀ s
  let ed := descOrderEquiv d
  fun r => makespanLB (w ∘ descOrderEquiv w) (d ∘ ed) * (d ∘ ed) r

private noncomputable def aasCutoff (w : J → ℝ) (i₀ : M) (s : M → ℝ) (k : ℕ) : ℕ :=
  aasEndIdx (w ∘ descOrderEquiv w) (aasCap w i₀ s) k

private theorem makespanLB_aas_slow_le {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₀ i : M} (hne : i ≠ i₀)
    {s : M → ℝ} (hs : ∀ m, 0 < s m) {β : ℝ} (hβ : 0 < β) :
    haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
    let p := w ∘ descOrderEquiv w
    let d := aasVirtualSpeedFrom i₀ s
    let d' := Function.update d i β
    makespanLB p (d' ∘ descOrderEquiv d') ≤ (5 / 4 : ℝ) * makespanLB p (d ∘ descOrderEquiv d) := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  intro p d d'
  set ed := descOrderEquiv d
  set T := makespanLB p (d ∘ ed)
  have hp (j) : 0 ≤ p j := hw _
  have hd := aasVirtualSpeedFrom_pos (i₀ := i₀) hs
  have hd_s (r) : 0 < (d ∘ ed) r := hd (ed r)
  have hT0 := makespanLB_nonneg hp hd_s
  have hdi := aasVirtualSpeedFrom_le_quarter_self hs hne
  let W (j) (m : M) : ℝ := fracJobWork p (d ∘ ed) j (ed.symm m)
  have hW_job (j) (m : M) (h : 0 < W j m) : p j / d m ≤ T := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      job_div_speed_le_makespanLB_of_fracJobWork_pos hp hd_s (antitone_comp_descOrderEquiv d) h
  have hW_load (m : M) : ∑ j, W j m ≤ T * d m :=
    (sum_fracJobWork_jobs hp hd_s (ed.symm m)).trans_le
      ((min_le_left _ _).trans_eq (by simp only [Function.comp_apply, Equiv.apply_symm_apply, T]))
  let Y (j) (m : M) : ℝ := if m = i then 0 else if m = i₀ then W j i₀ + W j i else W j m
  set ed' := descOrderEquiv d'
  refine makespanLB_le_of_workFeasible (p := p) (antitone_comp_descOrderEquiv w)
    (fun k => update_mem_posCosts hd i hβ (ed' k)) (fun j k => Y j (ed' k))
    (fun j k => by
      dsimp only [Y]
      split_ifs <;> linarith [fracJobWork_nonneg p (d ∘ ed) j (ed.symm (ed' k)),
        fracJobWork_nonneg p (d ∘ ed) j (ed.symm i), fracJobWork_nonneg p (d ∘ ed) j (ed.symm i₀)])
    (fun j => (Equiv.sum_comp ed' (Y j)).trans (by
      simp only [show ∀ m : M, Y j m =
          W j m + (if m = i₀ then W j i else 0) - (if m = i then W j i else 0) from fun m => by
            dsimp only [Y]
            split_ifs <;> simp_all,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, add_sub_cancel_right]
      exact (Equiv.sum_comp ed.symm _).trans (sum_fracJobWork_eq hp hd_s j)))
    (fun j k h => le_trans (by
      rcases eq_or_ne (ed' k) i with hmi | hmi
      · simp only [Y, hmi, ↓reduceIte, lt_self_iff_false] at h
      simp only [Function.update_of_ne hmi]
      rcases eq_or_ne (ed' k) i₀ with hm0 | hm0
      · simp only [Y, hm0, hne.symm, ↓reduceIte] at h ⊢
        exact (fracJobWork_nonneg p (d ∘ ed) j (ed.symm i₀)).eq_or_lt.elim
          (fun h0 => (div_le_div_of_nonneg_left (hp j) (hd i) (by linarith [hd i])).trans
            (hW_job j i (by linarith))) (hW_job j i₀)
      · exact hW_job j (ed' k) (by simpa only [Y, hmi, hm0, ↓reduceIte] using h))
      (by linarith : T ≤ 5 / 4 * T))
    fun k => by
      rcases eq_or_ne (ed' k) i with hmi | hmi
      · simp only [Y, hmi, ↓reduceIte, Finset.sum_const_zero]
        exact mul_nonneg (by positivity) (update_mem_posCosts hd i hβ _).le
      simp only [Function.update_of_ne hmi]
      rcases eq_or_ne (ed' k) i₀ with hm0 | hm0
      · simp only [Y, hm0, hne.symm, ↓reduceIte, Finset.sum_add_distrib]
        linarith [hW_load i₀, hW_load i, mul_le_mul_of_nonneg_left hdi hT0]
      · simp only [Y, hmi, hm0, ↓reduceIte]
        linarith [hW_load (ed' k), mul_nonneg hT0 (hd (ed' k)).le]

/-- Andelman–Azar–Sorani schedule parameterized by a designated fastest machine `i₀` and speed
vector `s : M → ℝ`. -/
@[expose] noncomputable def aasAllocFrom (w : J → ℝ) (i₀ : M) (s : M → ℝ) (j : J) : M :=
  haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let d := aasVirtualSpeedFrom i₀ s
  let ed := descOrderEquiv d
  let eJ := descOrderEquiv w
  let p := w ∘ eJ
  let T := makespanLB p (d ∘ ed)
  ed (aasAssignSorted p (fun r => T * (d ∘ ed) r) (eJ.symm j))

/-- The **Andelman–Azar–Sorani deterministic schedule** ([Lavi2007], Definition 12.9, p. 308):
picks the fastest machine `i₀` (breaking ties by `LinearOrder M`), computes virtual speeds `d`,
sorts machines by `(d, index)`, and runs greedy capacity-`T_LB(d) * d_r` assignment. -/
@[expose] noncomputable def aasAlloc (w : J → ℝ) (c : M → ℝ) (j : J) : M :=
  let s : M → ℝ := fun k => (c k)⁻¹
  let i₀ : M := descOrderEquiv s ⟨0, Fintype.card_pos⟩
  aasAllocFrom w i₀ s j

/-- Work assigned to machine `i` under `aasAlloc`. -/
@[expose] noncomputable def aasWork (w : J → ℝ) (c : M → ℝ) (i : M) : ℝ :=
  work w (aasAlloc w c) i

private theorem work_aasAllocFrom_eq_sum (w : J → ℝ) (i₀ : M) (s : M → ℝ) (i : M) :
    haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
    work w (aasAllocFrom w i₀ s) i =
      ∑ j : Fin (Fintype.card J) with
        aasAssignSorted (w ∘ descOrderEquiv w) (aasCap w i₀ s) j =
          (descOrderEquiv (aasVirtualSpeedFrom i₀ s)).symm i, (w ∘ descOrderEquiv w) j :=
  work_comp_equiv w (descOrderEquiv w) (descOrderEquiv (aasVirtualSpeedFrom i₀ s)) _ i

private theorem work_aasAllocFrom_eq {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₀ : M} {s : M → ℝ}
    (hs : ∀ m, 0 < s m) (i : M) :
    let ed := descOrderEquiv (aasVirtualSpeedFrom i₀ s)
    work w (aasAllocFrom w i₀ s) i =
      prefixSumNat (w ∘ descOrderEquiv w) (aasCutoff w i₀ s ((ed.symm i).val + 1)) -
        prefixSumNat (w ∘ descOrderEquiv w) (aasCutoff w i₀ s (ed.symm i).val) := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  intro ed
  rw [work_aasAllocFrom_eq_sum w i₀ s i]
  exact aasWorkSorted_eq (p := w ∘ descOrderEquiv w) (fun j => hw _) (by
    simpa only [aasCap, Finset.mul_sum] using
      sum_jobs_le_makespanLB_mul_sum_speeds (p := w ∘ descOrderEquiv w)
        (s := aasVirtualSpeedFrom i₀ s ∘ descOrderEquiv (aasVirtualSpeedFrom i₀ s))
        (fun j => hw _) (fun r => aasVirtualSpeedFrom_pos hs _)) (ed.symm i)

private theorem work_aasAllocFrom_bounds {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₀ : M} {s : M → ℝ}
    (hs : ∀ m, 0 < s m) (i : M) :
    haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
    let d := aasVirtualSpeedFrom i₀ s
    let T := makespanLB (w ∘ descOrderEquiv w) (d ∘ descOrderEquiv d)
    (i = i₀ → work w (aasAllocFrom w i₀ s) i ≤ (5 / 4 : ℝ) * (T * d i)) ∧
      (i ≠ i₀ → work w (aasAllocFrom w i₀ s) i ≤ 2 * (T * d i)) := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  intro d T
  set ed := descOrderEquiv d
  have hed0 := descOrderEquiv_aasVirtualSpeedFrom_zero (i₀ := i₀) hs
  rw [work_aasAllocFrom_eq_sum w i₀ s i]
  obtain ⟨h0, hpos⟩ := aasWorkSorted_upper_bound (p := w ∘ descOrderEquiv w) (d := d ∘ ed)
    (fun j => hw _) (fun r => aasVirtualSpeedFrom_pos hs (ed r)) (antitone_comp_descOrderEquiv d)
    (fun r hr => by
      simpa only [Function.comp_apply, d, ed, hed0] using
        aasVirtualSpeedFrom_le_quarter_self hs fun heq =>
          hr.ne' (congrArg Fin.val (ed.injective (heq.trans hed0.symm)))) (ed.symm i)
  have hcap_i : aasCap w i₀ s (ed.symm i) = T * d i := by
    simp only [aasCap, Function.comp_apply, Equiv.apply_symm_apply, T, ed, d]
  exact ⟨fun hi => hcap_i ▸ h0 (by rw [hi, descOrderEquiv_aasVirtualSpeedFrom_symm_self hs]),
    fun hne => hcap_i ▸ hpos (Nat.pos_of_ne_zero fun hv =>
      hne (by rw [← ed.apply_symm_apply i, show ed.symm i = ⟨0, Fintype.card_pos⟩ from Fin.ext hv,
        hed0]))⟩

/-- **Theorem 12.11 (`5`-approximation, makespan-lower-bound form)** ([Lavi2007], §12.2.1,
pp. 308–309): `aasAlloc w c` achieves makespan at most `5 * makespanLBOf w c` (the polynomial-time
clause is omitted and tracked under `#7789`). -/
theorem relatedMakespan_aasAlloc_le_makespanLBOf {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {c : M → ℝ}
    (hc : c ∈ posCosts) :
    relatedMakespan w c (aasAlloc w c) ≤ 5 * makespanLBOf w c := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  refine (relatedMakespan_le_iff ..).2 fun i => ?_
  set s : M → ℝ := fun k => (c k)⁻¹
  have hs (m : M) : 0 < s m := inv_pos.2 (hc m)
  set i₀ : M := descOrderEquiv s ⟨0, Fintype.card_pos⟩
  set d := aasVirtualSpeedFrom i₀ s
  set Td := makespanLB (w ∘ descOrderEquiv w) (d ∘ descOrderEquiv d)
  have hTd_le : Td ≤ (5 / 2 : ℝ) * makespanLBOf w c := by
    have hdiv := makespanLB_le_div_of_mul_le (p := w ∘ descOrderEquiv w) (fun j => hw _) hs
      (by norm_num : (0 : ℝ) < 2 / 5)
      (two_fifths_mul_le_aasVirtualSpeedFrom hs (descOrderEquiv_zero_max s))
    dsimp only [Td, d, i₀, makespanLBOf, Function.comp_def, s] at hdiv ⊢
    linarith
  have hw_le : work w (aasAllocFrom w i₀ s) i ≤ 2 * Td * s i := (eq_or_ne i i₀).elim
    (fun hi0 => by
      have h0 := (work_aasAllocFrom_bounds (i₀ := i₀) hw hs i).1 hi0
      rw [show aasVirtualSpeedFrom i₀ s i = (8 / 5 : ℝ) * s i from
        hi0 ▸ aasVirtualSpeedFrom_self i₀ s] at h0
      linarith)
    fun hi0 => by
      rw [mul_assoc]
      linarith [(work_aasAllocFrom_bounds (i₀ := i₀) hw hs i).2 hi0,
        mul_le_mul_of_nonneg_left (aasVirtualSpeedFrom_le_of_ne hs hi0)
          (makespanLB_nonneg (p := w ∘ descOrderEquiv w) (s := d ∘ descOrderEquiv d)
            (fun j => hw _) fun r => aasVirtualSpeedFrom_pos (i₀ := i₀) hs _)]
  have hmul : c i * work w (aasAllocFrom w i₀ s) i ≤ 2 * Td :=
    (mul_le_mul_of_nonneg_left hw_le (hc i).le).trans_eq <| by
      rw [mul_left_comm]
      simp only [s, mul_inv_cancel₀ (hc i).ne', mul_one]
  exact hmul.trans (by linarith)

/-- **Theorem 12.11 (`5`-approximation)** ([Lavi2007], §12.2.1, pp. 308–309):
`aasAlloc w c` achieves makespan at most `5 * optRelatedMakespan w c` (proved via
`relatedMakespan_aasAlloc_le_makespanLBOf` and `makespanLBOf_le_optRelatedMakespan`; the
polynomial-time clause is omitted and tracked under `#7789`). -/
theorem relatedMakespan_aasAlloc_le {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {c : M → ℝ}
    (hc : c ∈ posCosts) :
    relatedMakespan w c (aasAlloc w c) ≤ 5 * optRelatedMakespan w c :=
  (relatedMakespan_aasAlloc_le_makespanLBOf hw hc).trans
    (mul_le_mul_of_nonneg_left (makespanLBOf_le_optRelatedMakespan hw hc) (by norm_num))

private theorem mul_le_work_aasAllocFrom_of_lt {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₀ : M}
    {s : M → ℝ} (hs : ∀ m, 0 < s m) (i : M)
    (hfull : aasCutoff w i₀ s (((descOrderEquiv (aasVirtualSpeedFrom i₀ s)).symm i).val + 1) <
      Fintype.card J) :
    haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
    let d := aasVirtualSpeedFrom i₀ s
    makespanLB (w ∘ descOrderEquiv w) (d ∘ descOrderEquiv d) * d i ≤
      work w (aasAllocFrom w i₀ s) i := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  rw [work_aasAllocFrom_eq hw hs i]
  have hlt := ((descOrderEquiv (aasVirtualSpeedFrom i₀ s)).symm i).isLt
  simp only [aasCutoff, aasEndIdx, hlt, ↓reduceDIte] at hfull ⊢
  simpa only [aasCap, Function.comp_apply, Fin.eta, Equiv.apply_symm_apply] using
    target_le_of_aasNextEnd_lt _ hfull

private theorem work_aasAllocFrom_le_of_cap_bound {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {i₁ i₂ i : M} (hne : i ≠ i₂) {s₁ s₂ : M → ℝ} (hs₁ : ∀ m, 0 < s₁ m) (hs₂ : ∀ m, 0 < s₂ m)
    (hcap : haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
      let d₁ := aasVirtualSpeedFrom i₁ s₁
      let d₂ := aasVirtualSpeedFrom i₂ s₂
      2 * (makespanLB (w ∘ descOrderEquiv w) (d₂ ∘ descOrderEquiv d₂) * d₂ i) ≤
        makespanLB (w ∘ descOrderEquiv w) (d₁ ∘ descOrderEquiv d₁) * d₁ i)
    (hstart : aasCutoff w i₁ s₁ ((descOrderEquiv (aasVirtualSpeedFrom i₁ s₁)).symm i).val ≤
      aasCutoff w i₂ s₂ ((descOrderEquiv (aasVirtualSpeedFrom i₂ s₂)).symm i).val) :
    work w (aasAllocFrom w i₂ s₂) i ≤ work w (aasAllocFrom w i₁ s₁) i := by
  by_cases hfull : aasCutoff w i₁ s₁
      (((descOrderEquiv (aasVirtualSpeedFrom i₁ s₁)).symm i).val + 1) < Fintype.card J
  · exact ((work_aasAllocFrom_bounds hw hs₂ i).2 hne).trans
      (hcap.trans (mul_le_work_aasAllocFrom_of_lt hw hs₁ i hfull))
  · rw [work_aasAllocFrom_eq hw hs₂ i, work_aasAllocFrom_eq hw hs₁ i]
    dsimp only [aasCutoff] at hfull hstart ⊢
    rw [le_antisymm (aasEndIdx_le_n _ _ _) (not_lt.mp hfull)]
    exact sub_le_sub (prefixSumNat_mono (p := w ∘ descOrderEquiv w) (fun j => hw _)
        (aasEndIdx_le_n _ _ _))
      (prefixSumNat_mono (p := w ∘ descOrderEquiv w) (fun j => hw _) hstart)

private theorem aasWorkFrom_mono_fastest {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₀ : M} {s : M → ℝ}
    (hs : ∀ m, 0 < s m) {x : ℝ} (hx : 0 < x) (hxle : x ≤ s i₀) :
    work w (aasAllocFrom w i₀ (Function.update s i₀ x)) i₀ ≤ work w (aasAllocFrom w i₀ s) i₀ := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  have hs' := update_mem_posCosts hs i₀ hx
  obtain ⟨hd'_self, hd'_ge⟩ := aasVirtualSpeedFrom_update_fastest_ge hs hx hxle
  rw [work_aasAllocFrom_eq hw hs' i₀, work_aasAllocFrom_eq hw hs i₀]
  simp only [aasCutoff, descOrderEquiv_aasVirtualSpeedFrom_symm_self hs,
    descOrderEquiv_aasVirtualSpeedFrom_symm_self hs', aasEndIdx_zero, prefixSumNat_zero, sub_zero]
  refine prefixSumNat_mono (fun j => hw _) (aasEndIdx_mono_of_cap_le (fun j => hw _)
    Fintype.card_pos fun l hl => ?_)
  rw [show l = ⟨0, Fintype.card_pos⟩ from Fin.ext (Nat.lt_one_iff.1 hl)]
  simp only [aasCap, Function.comp_apply, descOrderEquiv_aasVirtualSpeedFrom_zero hs,
    descOrderEquiv_aasVirtualSpeedFrom_zero hs', hd'_self]
  exact (mul_le_mul_of_nonneg_right
    (makespanLB_le_div_of_mul_le (p := w ∘ descOrderEquiv w) (fun j => hw _)
      (aasVirtualSpeedFrom_pos hs) (div_pos hx (hs i₀)) hd'_ge)
    (mul_pos (div_pos hx (hs i₀)) (aasVirtualSpeedFrom_pos hs i₀)).le).trans_eq
    (by rw [← mul_assoc, div_mul_cancel₀ _ (div_pos hx (hs i₀)).ne'])

private theorem aasWorkFrom_mono_nonfastest {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₀ i : M}
    (hne : i ≠ i₀) {s : M → ℝ} (hs : ∀ m, 0 < s m) {x : ℝ} (hx : 0 < x) (hxle : x ≤ s i) :
    work w (aasAllocFrom w i₀ (Function.update s i x)) i ≤ work w (aasAllocFrom w i₀ s) i := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  have hs' := update_mem_posCosts hs i hx
  set d := aasVirtualSpeedFrom i₀ s
  set d' := aasVirtualSpeedFrom i₀ (Function.update s i x)
  obtain ⟨hd'_other, hd'_eq | hd'_drop⟩ := aasVirtualSpeedFrom_update_ne_cases hs hne hx hxle
  · rw [show aasAllocFrom w i₀ (Function.update s i x) = aasAllocFrom w i₀ s from funext fun _ => by
      simp only [aasAllocFrom, show aasVirtualSpeedFrom i₀ (Function.update s i x) =
          aasVirtualSpeedFrom i₀ s from
        funext fun m => (eq_or_ne m i).elim (· ▸ hd'_eq) (hd'_other m)]]
  · have hd'_upd : d' = Function.update d i (d' i) := funext fun m =>
      (eq_or_ne m i).elim (fun h => by rw [h, Function.update_self]) fun hmi =>
        (Function.update_of_ne hmi ..).symm ▸ hd'_other m hmi
    have hd'_pos := aasVirtualSpeedFrom_pos (i₀ := i₀) hs' i
    have hd'_lt : d' i < d i := by linarith [aasVirtualSpeedFrom_pos (i₀ := i₀) hs i]
    set p := w ∘ descOrderEquiv w
    have hT_le : makespanLB p (d ∘ descOrderEquiv d) ≤ makespanLB p (d' ∘ descOrderEquiv d') :=
      makespanLB_anti_of_le (fun j => hw _) (fun r => aasVirtualSpeedFrom_pos hs' _)
        (descOrderEquiv_mono_of_le fun m =>
          (eq_or_ne m i).elim (· ▸ hd'_lt.le) fun hmi => (hd'_other m hmi).le)
    refine work_aasAllocFrom_le_of_cap_bound hw hne hs hs' ?_
      ((aasEndIdx_mono_of_cap_le (fun j => hw _) ((descOrderEquiv d).symm i).isLt.le
          fun l hl => ?_).trans
        (aasEndIdx_mono p _ (show (descOrderEquiv d).symm i ≤ (descOrderEquiv d').symm i from
          hd'_upd.symm ▸ (descOrderEquiv_update_prefix_eq hd'_lt).2)))
    · have hT'_le : makespanLB p (d' ∘ descOrderEquiv d') ≤
          (5 / 4 : ℝ) * makespanLB p (d ∘ descOrderEquiv d) :=
        hd'_upd.symm ▸ makespanLB_aas_slow_le hw hne hs hd'_pos
      have hT0 := makespanLB_nonneg (p := p) (s := d ∘ descOrderEquiv d) (fun j => hw _) fun r =>
        aasVirtualSpeedFrom_pos (i₀ := i₀) hs _
      linarith [mul_le_mul hT'_le hd'_drop hd'_pos.le (by positivity)]
    · have hd_eq : (d' ∘ descOrderEquiv d') l = (d ∘ descOrderEquiv d) l :=
        hd'_upd.symm ▸ descOrderEquiv_update_prefix_apply hd'_lt hl
      change makespanLB p (d ∘ descOrderEquiv d) * (d ∘ descOrderEquiv d) l ≤
        makespanLB p (d' ∘ descOrderEquiv d') * (d' ∘ descOrderEquiv d') l
      rw [hd_eq]
      exact mul_le_mul_of_nonneg_right hT_le (aasVirtualSpeedFrom_pos (i₀ := i₀) hs _).le

private theorem aasWorkFrom_swap_fastest {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₁ i₂ : M}
    (hne : i₁ ≠ i₂) {s : M → ℝ} (hs : ∀ m, 0 < s m) (heq : s i₁ = s i₂) :
    work w (aasAllocFrom w i₂ s) i₁ ≤ work w (aasAllocFrom w i₁ s) i₁ := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  set d₁ := aasVirtualSpeedFrom i₁ s
  set d₂ := aasVirtualSpeedFrom i₂ s
  have hd_eq : d₂ ∘ descOrderEquiv d₂ = d₁ ∘ descOrderEquiv d₁ := funext fun k => by
    rw [show d₂ = d₁ ∘ Equiv.swap i₁ i₂ from funext (aasVirtualSpeedFrom_swap heq)]
    exact descOrderEquiv_comp_equiv d₁ (Equiv.swap i₁ i₂) k
  refine work_aasAllocFrom_le_of_cap_bound hw hne hs hs ?_
    (descOrderEquiv_aasVirtualSpeedFrom_symm_self hs ▸ Nat.zero_le _)
  have hd2 : d₂ i₁ = (2 / 5 : ℝ) * s i₁ := by
    simp only [d₂, aasVirtualSpeedFrom, hne, ↓reduceIte, ← heq,
      aasExponent_eq_one_of_ge (hs i₁) (hs i₁) (by linarith [hs i₁]), pow_one]
    linarith
  change 2 * (makespanLB (w ∘ descOrderEquiv w) (d₂ ∘ descOrderEquiv d₂) * d₂ i₁) ≤
    makespanLB (w ∘ descOrderEquiv w) (d₁ ∘ descOrderEquiv d₁) * d₁ i₁
  rw [hd_eq, hd2, show d₁ i₁ = (8 / 5 : ℝ) * s i₁ from aasVirtualSpeedFrom_self i₁ s,
    mul_left_comm _ (2 / 5 : ℝ), mul_left_comm _ (8 / 5 : ℝ), ← mul_assoc]
  linarith [mul_nonneg
    (makespanLB_nonneg (p := w ∘ descOrderEquiv w) (s := d₁ ∘ descOrderEquiv d₁) (fun j => hw _)
      fun r => aasVirtualSpeedFrom_pos (i₀ := i₁) hs _) (hs i₁).le]

/-- **Lemma 12.10** ([Lavi2007], §12.2.1, p. 309): the Andelman–Azar–Sorani deterministic work
rule `aasWork w` is antitone in each machine's unit cost `c i` (equivalently, monotone
nondecreasing in its speed `s i = 1 / c i`). -/
theorem aasWork_isAntitoneWork {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    IsAntitoneWork (aasWork (M := M) (J := J) w) := by
  refine isAntitoneWork_of_inv_mono (g := fun s i =>
    work w (aasAllocFrom w (descOrderEquiv s ⟨0, Fintype.card_pos⟩) s) i)
    fun sa hsa i x hx hlt_s => ?_
  set sb := Function.update sa i x
  set ia := descOrderEquiv sa ⟨0, Fintype.card_pos⟩
  set ib := descOrderEquiv sb ⟨0, Fintype.card_pos⟩
  by_cases hia : i = ia
  · rw [← hia]
    by_cases hib : i = ib
    · exact hib ▸ aasWorkFrom_mono_fastest hw hsa hx hlt_s.le
    · have hx_le_sib : x ≤ sa ib := by
        have hmax : sb i ≤ sb ib := descOrderEquiv_zero_max sb i
        simpa only [sb, Function.update_self, Function.update_of_ne (Ne.symm hib)] using hmax
      set sMid := Function.update sa i (sa ib)
      have hsMid := update_mem_posCosts hsa i (hsa ib)
      exact (show work w (aasAllocFrom w ib sb) i ≤ work w (aasAllocFrom w ib sMid) i by
          rw [show sb = Function.update sMid i x by simp only [sb, sMid, Function.update_idem]]
          exact aasWorkFrom_mono_nonfastest hw hib hsMid hx
            (by simpa only [sMid, Function.update_self] using hx_le_sib)).trans <|
        (aasWorkFrom_swap_fastest hw hib hsMid
          (by simp only [Function.update_self, Function.update_of_ne (Ne.symm hib)])).trans <|
        aasWorkFrom_mono_fastest (i₀ := i) hw hsa (hsa ib) (hia ▸ descOrderEquiv_zero_max sa ib)
  · have hib_eq : ib = ia := (descOrderEquiv_update_prefix_eq hlt_s).1 ⟨0, Fintype.card_pos⟩
      (Fin.lt_def.2 (Nat.pos_of_ne_zero fun hv => hia (by
        rw [← (descOrderEquiv sa).apply_symm_apply i,
          show (descOrderEquiv sa).symm i = ⟨0, Fintype.card_pos⟩ from Fin.ext hv])))
    rw [hib_eq]
    exact aasWorkFrom_mono_nonfastest hw hia hsa hx hlt_s.le

/-- The **Andelman–Azar–Sorani deterministic mechanism** ([Lavi2007], Definition 12.9 &
Theorem 12.11, pp. 308–309): pairs `aasWork w` with Archer–Tardos payments. -/
@[expose] noncomputable def aasMechanism (w : J → ℝ) : CostMechanism M :=
  archerTardosMechanism (aasWork w)

end NonemptyAAS

section NontrivialAAS

variable {M J : Type*} [Fintype M] [LinearOrder M] [Nontrivial M] [Fintype J] [LinearOrder J]

/-- With at least two machines (`[Nontrivial M]`), `aasWork w` assigns zero work to machine `i`
whenever `c i` is sufficiently large. -/
theorem aasWork_eq_zero_of_large_cost {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {c : M → ℝ}
    (hc : c ∈ posCosts) (i : M) :
    ∃ C : ℝ, ∀ x : ℝ, C < x → aasWork w (Function.update c i x) i = 0 := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  set p := w ∘ descOrderEquiv w
  obtain ⟨k₀, hk₀⟩ := exists_ne i
  obtain ⟨C, hC⟩ := exists_largeCost_sum_jobs_le_makespanLB_mul_speedBefore (p := p) (fun j => hw _)
    hc i (by norm_num : (0 : ℝ) < 2 / 5)
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨hx_pos, hx_r, hbound⟩ := hC x hx
  set sx : M → ℝ := fun r => (Function.update c i x r)⁻¹
  have hsx (r : M) : 0 < sx r := inv_pos.2 (update_mem_posCosts hc i hx_pos r)
  set i₀ : M := descOrderEquiv sx ⟨0, Fintype.card_pos⟩
  have hi_ne : i ≠ i₀ := fun heq => by
    have hle : sx k₀ ≤ sx i := heq ▸ descOrderEquiv_zero_max sx k₀
    simp only [sx, Function.update_self, Function.update_of_ne hk₀] at hle
    have h1 := hx_r k₀
    norm_num at h1
    linarith [inv_strictAnti₀ (hc k₀) (by linarith [hc k₀] : c k₀ < x)]
  have hP_le := hbound (aasVirtualSpeedFrom i₀ sx) (aasVirtualSpeedFrom_pos hsx)
    (by simpa only [sx, Function.update_self] using aasVirtualSpeedFrom_le_of_ne hsx hi_ne)
    fun r hr => by simpa only [sx, Function.update_of_ne hr] using
      two_fifths_mul_le_aasVirtualSpeedFrom hsx (descOrderEquiv_zero_max sx) r
  have hle_P (k : ℕ) : prefixSumNat p (aasCutoff w i₀ sx k) ≤ ∑ j, p j :=
    prefixSumNat_ge_n p le_rfl ▸ prefixSumNat_mono (fun j => hw _) (aasEndIdx_le_n _ _ k)
  have hpref : prefixSumNat p (aasCutoff w i₀ sx
      ((descOrderEquiv (aasVirtualSpeedFrom i₀ sx)).symm i).val) = ∑ j, p j :=
    (lt_or_ge _ (Fintype.card J)).elim (fun hlt => le_antisymm (hle_P _)
      ((show ∑ j, p j ≤ ∑ l : Fin (Fintype.card M) with
            l.val < ((descOrderEquiv (aasVirtualSpeedFrom i₀ sx)).symm i).val, aasCap w i₀ sx l by
          simpa only [aasCap, speedBefore, Finset.mul_sum, Fin.lt_def] using hP_le).trans
        (sum_cap_le_prefixSumNat_aasEndIdx _
          ((descOrderEquiv (aasVirtualSpeedFrom i₀ sx)).symm i).isLt.le hlt))) (prefixSumNat_ge_n p)
  unfold aasWork aasAlloc
  dsimp only
  rw [work_aasAllocFrom_eq hw hsx i, hpref, le_antisymm (hle_P _)
    (hpref ▸ prefixSumNat_mono (fun j => hw _) (aasEndIdx_mono _ _ (Nat.le_succ _))), sub_self]

/-- With at least two machines (`[Nontrivial M]`), `aasWork w` has an integrable tail on every
`(a, ∞)`. -/
theorem aasWork_hasIntegrableTail {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    HasIntegrableTail (aasWork (M := M) (J := J) w) :=
  hasIntegrableTail_of_antitone_of_eventually_zero (aasWork_isAntitoneWork hw)
    fun _ hc i => aasWork_eq_zero_of_large_cost hw hc i

/-- **Theorem 12.11 (deterministic truthfulness)** ([Lavi2007], §12.2.1, p. 309): for `m ≥ 2`
related machines and nonnegative job weights, `aasMechanism w` is DSIC. -/
theorem aasMechanism_isDSIC {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (aasMechanism (M := M) (J := J) w).IsDSIC :=
  archerTardosMechanism_isDSIC (aasWork_isAntitoneWork hw) (aasWork_hasIntegrableTail hw)

/-- **Theorem 12.11 (individual rationality)** ([Lavi2007], §12.2.1, p. 309): for `m ≥ 2`
related machines and nonnegative job weights, `aasMechanism w` is individually rational. -/
theorem aasMechanism_isIR {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (aasMechanism (M := M) (J := J) w).IsIR :=
  archerTardosMechanism_isIR (fun c _ i => work_nonneg hw (aasAlloc w c) i)
    (aasWork_hasIntegrableTail hw)

end NontrivialAAS

end Cslib.GameTheory.Mechanism.RelatedScheduling
