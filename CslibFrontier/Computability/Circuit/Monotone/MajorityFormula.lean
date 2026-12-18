/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.DepthHierarchy
public import CslibFrontier.Computability.Circuit.Monotone.Formula
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Valiant's `O(n^{5.3})` monotone formula for majority and `Majority ∈ mNC¹`

This module formalizes Valiant's probabilistic construction [Valiant1984Majority] showing that the
`n`-bit majority function (`Cslib.majority`) is computed by a fan-in-two monotone formula of leaf
size and gate count `O(n^{5.3})` and depth `O(log n)`, placing `Language.ofSlices majority` in
non-uniform monotone `NC¹` (`Cslib.Circuits.Monotone.MonotoneNC 1`).

## Construction and proof

1. **Four-leaf amplification step (`Cslib.Circuits.Monotone.valiantStep`):** given four formulas
   `F₀, F₁, F₂, F₃`, form `(F₀ ∨ F₁) ∧ (F₂ ∨ F₃)`. If `F₀, …, F₃` are drawn independently from a
   finite uniform distribution with acceptance probability `p` on input `x`, then the combined
   formula accepts `x` with probability
   `valiantPoly p = (1 - (1 - p) ^ 2) ^ 2 = p ^ 2 * (2 - p) ^ 2`.
2. **Base distribution (`n ≥ 2`):** let `t = (n + 1) / 2`, `p_* = (3 - √5) / 2`, and
   `M = ⌈(2 * t - 1) / (2 * p_*)⌉₊ ≥ n`. Sampling uniformly from the `n` input leaves together
   with `M - n` copies of `const false` yields acceptance probability `weight x / M`, separated
   from the unstable fixed point `p_*` by at least `1 / (30 * n)` on every input `x : BitString n`
   (for both even and odd `n`).
3. **Three-stage analysis of `r = r₁ + 14 + r₂` iterations:**
   - *Linear amplification (`r₁` rounds):* using the exact identity
     `valiantPoly p - p_* = (p - p_*) * (1 + p * (1 - p) * (3 - p_* - p))`, every step in
     `[0.379, 0.385]` expands `|p - p_*|` by at least `61 / 40 = 1.525`. Picking the minimal
     `r₁` with `(61 / 40) ^ r₁ > n` moves every input outside `(0.379, 0.385)`. Since
     `(61 / 40) ^ 33 > 4 ^ 10` and `(61 / 40) ^ 2 > 2`, we have `4 ^ r₁ ≤ 4 * n ^ (33 / 10)` and
     `r₁ ≤ 2 * (⌊log₂ n⌋ + 1)`.
   - *Constant-round escape (`14` rounds):* monotonicity of `valiantPoly` along explicit 3-digit
     rational chains drives `p ≤ 0.379` down to `≤ 1 / 16` and `p ≥ 0.385` up to `≥ 15 / 16`.
   - *Quadratic squaring (`r₂ = ⌈log₂ (n + 1)⌉` rounds):* on both tails, `4 * err` squares at
     every step, reaching `err < 2 ^ (-(n + 1))` with `4 ^ r₂ ≤ 4 * (n + 1) ^ 2`.
4. **Union bound:** summing failure probabilities over all `2 ^ n` inputs gives expected error
   count `< 2 ^ n * 2 ^ (-(n + 1)) = 1 / 2 < 1`, so some monotone formula in the finite product
   sample space computes `majority n` on every input, with leaf size
   `≤ 4 ^ 16 * (n + 1) ^ (53 / 10)`, gate size `≤ 2 * 4 ^ 16 * (n + 1) ^ (53 / 10)`, and depth
   `≤ 35 * (⌊log₂ (n + 1)⌋ + 1)`.

Note that Valiant's construction is non-uniform (existential via the probabilistic method);
derandomized/explicit monotone `O(log n)`-depth constructions (e.g., AKS sorting networks) are not
formalized here.

## Main definitions

* `Cslib.Circuits.Monotone.valiantStep`: the 4-leaf monotone amplification gadget
  `(F₀ ∨ F₁) ∧ (F₂ ∨ F₃)`.
* `Cslib.Circuits.Monotone.valiantPoly`: the acceptance-probability polynomial
  `p ^ 2 * (2 - p) ^ 2`.

## Main results

* `Cslib.Circuits.Monotone.exists_monotoneFormula_majority`: `majority n` has a monotone formula
  simultaneously of leaf size `O(n^{53/10})`, gate size `O(n^{53/10})`, and depth `O(log n)`.
* `Cslib.Circuits.Monotone.eformulaDepth_majority_le`: monotone formula depth
  `eformulaDepth (majority n) ≤ C' * (⌊log₂ (n + 1)⌋ + 1)`.
* `Cslib.Circuits.Monotone.majority_mem_MonotoneNC_one`:
  `Language.ofSlices majority ∈ MonotoneNC 1`.

## References

* [L. G. Valiant, *Short Monotone Formulae for the Majority Function*, Journal of Algorithms 5(3),
  363–366, 1984][Valiant1984Majority]
-/

public section

namespace Cslib.Circuits.Monotone

open Finset

/-! ### Valiant's 4-leaf gadget and acceptance polynomial -/

/-- Valiant's 4-leaf monotone amplification gadget `(F₀ ∨ F₁) ∧ (F₂ ∨ F₃)`
[Valiant1984Majority]. -/
@[expose] def valiantStep {n : ℕ} (F₀ F₁ F₂ F₃ : Formula signature n) : Formula signature n :=
  and (or F₀ F₁) (or F₂ F₃)

/-- Acceptance-probability map `g(p) = p ^ 2 * (2 - p) ^ 2` of `valiantStep` on i.i.d. inputs
with acceptance probability `p`. -/
@[expose] def valiantPoly (p : ℝ) : ℝ :=
  p ^ 2 * (2 - p) ^ 2

private theorem leafSize_const {n : ℕ} (b : Bool) :
    (const b : Formula signature n).leafSize = 0 := rfl

private theorem leafSize_and {n : ℕ} (F G : Formula signature n) :
    (and F G).leafSize = F.leafSize + G.leafSize :=
  Fin.sum_univ_two _

private theorem leafSize_or {n : ℕ} (F G : Formula signature n) :
    (or F G).leafSize = F.leafSize + G.leafSize :=
  Fin.sum_univ_two _

private theorem size_const {n : ℕ} (b : Bool) :
    (const b : Formula signature n).size = 1 := rfl

private theorem size_and {n : ℕ} (F G : Formula signature n) :
    (and F G).size = F.size + G.size + 1 := by
  simp [and, Fin.sum_univ_two]

private theorem size_or {n : ℕ} (F G : Formula signature n) :
    (or F G).size = F.size + G.size + 1 := by
  simp [or, Fin.sum_univ_two]

private theorem depth_const {n : ℕ} (b : Bool) :
    (const b : Formula signature n).depth = 1 := rfl

private theorem depth_and {n : ℕ} (F G : Formula signature n) :
    (and F G).depth = max F.depth G.depth + 1 := by
  simp [and, Fin.univ_succ]

private theorem depth_or {n : ℕ} (F G : Formula signature n) :
    (or F G).depth = max F.depth G.depth + 1 := by
  simp [or, Fin.univ_succ]

/-- Evaluating `valiantStep F₀ F₁ F₂ F₃` computes `(F₀ || F₁) && (F₂ || F₃)`. -/
@[simp] theorem eval_valiantStep {n : ℕ} (F₀ F₁ F₂ F₃ : Formula signature n) (x : BitString n) :
    (valiantStep F₀ F₁ F₂ F₃).eval interpretation x =
      ((F₀.eval interpretation x || F₁.eval interpretation x) &&
        (F₂.eval interpretation x || F₃.eval interpretation x)) :=
  rfl

/-- `valiantStep` sums the leaf sizes of its four subformulas. -/
@[simp] theorem leafSize_valiantStep {n : ℕ} (F₀ F₁ F₂ F₃ : Formula signature n) :
    (valiantStep F₀ F₁ F₂ F₃).leafSize =
      F₀.leafSize + F₁.leafSize + (F₂.leafSize + F₃.leafSize) := by
  simp only [valiantStep, leafSize_and, leafSize_or]

/-- `valiantStep` adds three binary gates above its four subformulas. -/
@[simp] theorem size_valiantStep {n : ℕ} (F₀ F₁ F₂ F₃ : Formula signature n) :
    (valiantStep F₀ F₁ F₂ F₃).size =
      F₀.size + F₁.size + F₂.size + F₃.size + 3 := by
  simp only [valiantStep, size_and, size_or]
  omega

/-- `valiantStep` increases depth by two above the deepest of its four subformulas. -/
@[simp] theorem depth_valiantStep {n : ℕ} (F₀ F₁ F₂ F₃ : Formula signature n) :
    (valiantStep F₀ F₁ F₂ F₃).depth =
      max (max F₀.depth F₁.depth) (max F₂.depth F₃.depth) + 2 := by
  simp only [valiantStep, depth_and, depth_or]
  omega

/-- Algebraic form matching `Pr[(F₀ ∨ F₁) ∧ (F₂ ∨ F₃)] = (1 - (1 - p) ^ 2) ^ 2`. -/
theorem valiantPoly_eq_one_sub_sq_sq (p : ℝ) :
    valiantPoly p = (1 - (1 - p) ^ 2) ^ 2 := by
  unfold valiantPoly
  ring

/-! ### Finite uniform formula distributions and the probabilistic union bound -/

/-- There exists a finite nonempty uniform sample space of monotone formulas on `n` inputs, each
with `leafSize ≤ L`, `size ≤ S`, and `depth ≤ d`, whose acceptance fraction on every input `x`
equals `p x`. -/
private def RealizedProb (n L S d : ℕ) (p : BitString n → ℝ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (F : α → Formula signature n),
    (∀ ω, (F ω).leafSize ≤ L ∧ (F ω).size ≤ S ∧ (F ω).depth ≤ d) ∧
    ∀ x : BitString n,
      ((Finset.univ.filter fun ω => (F ω).eval interpretation x = true).card : ℝ) /
        (Fintype.card α : ℝ) = p x

private theorem RealizedProb.valiantStep {n L S d : ℕ} {p : BitString n → ℝ}
    (hp : RealizedProb n L S d p) :
    RealizedProb n (4 * L) (4 * S + 3) (d + 2) (fun x => valiantPoly (p x)) := by
  obtain ⟨α, _, _, F, hbounds, hprob⟩ := hp
  refine ⟨(α × α) × (α × α), inferInstance, inferInstance,
    fun ω => Monotone.valiantStep (F ω.1.1) (F ω.1.2) (F ω.2.1) (F ω.2.2), fun ω => ?_, fun x => ?_⟩
  · have h0 := hbounds ω.1.1
    have h1 := hbounds ω.1.2
    have h2 := hbounds ω.2.1
    have h3 := hbounds ω.2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [leafSize_valiantStep]; omega
    · rw [size_valiantStep]; omega
    · rw [depth_valiantStep]; omega
  · classical
    let A : Finset α := Finset.univ.filter fun ω => (F ω).eval interpretation x = true
    let B : Finset (α × α) := Finset.univ.filter fun u => u.1 ∈ A ∨ u.2 ∈ A
    have hfilter : (Finset.univ.filter fun ω : (α × α) × (α × α) =>
        (Monotone.valiantStep (F ω.1.1) (F ω.1.2) (F ω.2.1) (F ω.2.2)).eval
          interpretation x = true) = B ×ˢ B := by
      ext ⟨⟨a, b⟩, ⟨c, e⟩⟩
      simp [A, B, eval_valiantStep, Bool.and_eq_true, Bool.or_eq_true]
    have hBcompl : B = Finset.univ \ (Aᶜ ×ˢ Aᶜ) := by
      ext ⟨a, b⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_product, Finset.mem_compl]
      tauto
    have hBcard : (B.card : ℝ) = (Fintype.card α : ℝ) ^ 2 -
        ((Fintype.card α : ℝ) - (A.card : ℝ)) ^ 2 := by
      have hsub : Aᶜ ×ˢ Aᶜ ⊆ (Finset.univ : Finset (α × α)) := Finset.subset_univ _
      have hnat : B.card = (Fintype.card α) ^ 2 - (Fintype.card α - A.card) ^ 2 := by
        rw [hBcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
          Finset.card_product, Finset.card_compl, sq, sq]
      have hAle : A.card ≤ Fintype.card α := by
        simpa only [Finset.card_univ] using Finset.card_le_univ A
      have hsq : (Fintype.card α - A.card) ^ 2 ≤ (Fintype.card α) ^ 2 :=
        Nat.pow_le_pow_left (Nat.sub_le _ _) 2
      rw [hnat, Nat.cast_sub hsq]
      push_cast [Nat.cast_sub hAle]
      ring
    have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    have hN4 : (Fintype.card ((α × α) × (α × α)) : ℝ) = (Fintype.card α : ℝ) ^ 4 := by
      simp only [Fintype.card_prod, Nat.cast_mul]
      ring
    dsimp only
    rw [hfilter, Finset.card_product, Nat.cast_mul, hBcard, hN4, ← hprob x]
    change (((Fintype.card α : ℝ) ^ 2 - ((Fintype.card α : ℝ) - (A.card : ℝ)) ^ 2) *
        ((Fintype.card α : ℝ) ^ 2 - ((Fintype.card α : ℝ) - (A.card : ℝ)) ^ 2)) /
        (Fintype.card α : ℝ) ^ 4 =
      valiantPoly ((A.card : ℝ) / (Fintype.card α : ℝ))
    rw [valiantPoly_eq_one_sub_sq_sq]
    field_simp [hcard_pos.ne']

private theorem RealizedProb.iterValiant {n : ℕ} {p : BitString n → ℝ}
    (hp : RealizedProb n 1 1 1 p) (r : ℕ) :
    RealizedProb n (4 ^ r) (2 * 4 ^ r - 1) (2 * r + 1) (fun x => valiantPoly^[r] (p x)) := by
  induction r with
  | zero =>
    simpa only [pow_zero, mul_one, Nat.sub_self, mul_zero, zero_add, Function.iterate_zero,
      id_eq] using hp
  | succ r ih =>
    have hstep := ih.valiantStep
    have h1 : 4 * 4 ^ r = 4 ^ (r + 1) := by ring
    have h2 : 4 * (2 * 4 ^ r - 1) + 3 = 2 * 4 ^ (r + 1) - 1 := by
      have hpos : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by decide)
      omega
    have h3 : 2 * r + 1 + 2 = 2 * (r + 1) + 1 := by omega
    have h4 : (fun x => valiantPoly (valiantPoly^[r] (p x))) =
        (fun x => valiantPoly^[r + 1] (p x)) := by
      funext x
      exact (Function.iterate_succ_apply' valiantPoly r (p x)).symm
    rwa [h1, h2, h3, h4] at hstep

private theorem RealizedProb.exists_computes {n L S d : ℕ} {p : BitString n → ℝ}
    (hp : RealizedProb n L S d p) {f : BooleanFunction n}
    (hfail : ∑ x : BitString n, (if f x = true then 1 - p x else p x) < 1) :
    ∃ F : Formula signature n,
      F.Computes interpretation f ∧ F.leafSize ≤ L ∧ F.size ≤ S ∧ F.depth ≤ d := by
  classical
  obtain ⟨α, _, _, F, hbounds, hprob⟩ := hp
  let bad (x : BitString n) : Finset α :=
    Finset.univ.filter fun ω => (F ω).eval interpretation x ≠ f x
  have hbad_prob (x : BitString n) :
      ((bad x).card : ℝ) / (Fintype.card α : ℝ) = if f x = true then 1 - p x else p x := by
    have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    cases hfx : f x with
    | true =>
      simp only [↓reduceIte, ← hprob x]
      have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
        (fun ω => (F ω).eval interpretation x = true)
      rw [Finset.card_univ] at hsplit
      have hbad_eq : (bad x).card =
          (Finset.univ.filter fun ω => ¬ (F ω).eval interpretation x = true).card := by
        simp [bad, hfx]
      rw [hbad_eq]
      field_simp [hpos.ne']
      cast_linarith [hsplit]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ← hprob x]
      have heq : bad x = Finset.univ.filter fun ω => (F ω).eval interpretation x = true := by
        ext ω; simp [bad, hfx]
      rw [heq]
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_real : (∑ x : BitString n, ((bad x).card : ℝ)) / (Fintype.card α : ℝ) < 1 := by
    rw [Finset.sum_div]
    simpa only [hbad_prob] using hfail
  have hsum_lt_real : (∑ x : BitString n, ((bad x).card : ℝ)) < (Fintype.card α : ℝ) :=
    (div_lt_one hcard_pos).mp hsum_real
  have hsum_lt : ∑ x : BitString n, (bad x).card < Fintype.card α := by
    exact_mod_cast hsum_lt_real
  have hunion_lt : (Finset.univ.biUnion bad).card < (Finset.univ : Finset α).card := by
    rw [Finset.card_univ]
    exact Finset.card_biUnion_le.trans_lt hsum_lt
  have hne : (Finset.univ \ Finset.univ.biUnion bad).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hsub : (Finset.univ : Finset α) ⊆ Finset.univ.biUnion bad :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hunion_lt)
  obtain ⟨ω, hω⟩ := hne
  have hnotmem : ω ∉ Finset.univ.biUnion bad := (Finset.mem_sdiff.mp hω).2
  refine ⟨F ω, fun x => ?_, (hbounds ω).1, (hbounds ω).2.1, (hbounds ω).2.2⟩
  by_contra hneq
  exact hnotmem (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
    Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hneq⟩⟩)

/-! ### Algebraic dynamics of `valiantPoly` around `p* = (3 - √5) / 2` -/

/-- The unstable fixed point `p* = (3 - √5) / 2` of `valiantPoly`. -/
private noncomputable def pStar : ℝ := (3 - Real.sqrt 5) / 2

private theorem pStar_sq : pStar ^ 2 - 3 * pStar + 1 = 0 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  unfold pStar
  linear_combination h5 / 4

private theorem pStar_bounds : (38195 / 100000 : ℝ) < pStar ∧ pStar < 382 / 1000 := by
  have hlo : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 5 < 22361 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold pStar
  constructor <;> linarith

private theorem valiantPoly_sub_pStar (p : ℝ) :
    valiantPoly p - pStar = (p - pStar) * (1 + p * (1 - p) * (3 - pStar - p)) := by
  unfold valiantPoly
  linear_combination p * (p - 1) * pStar_sq

private theorem valiantPoly_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    valiantPoly p ≤ valiantPoly q := by
  have hdiff : valiantPoly q - valiantPoly p =
      (q - p) * (2 - p - q) * (p * (2 - p) + q * (2 - q)) := by
    unfold valiantPoly; ring
  have h1 : 0 ≤ q - p := by linarith
  have h2 : 0 ≤ 2 - p - q := by linarith
  have h3 : 0 ≤ p * (2 - p) + q * (2 - q) := by nlinarith
  have hnn : 0 ≤ valiantPoly q - valiantPoly p := by
    rw [hdiff]; positivity
  linarith

private theorem valiantPoly_mem_unit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ valiantPoly p ∧ valiantPoly p ≤ 1 := by
  have h0 : valiantPoly 0 = 0 := by norm_num [valiantPoly]
  have h1 : valiantPoly 1 = 1 := by norm_num [valiantPoly]
  exact ⟨h0 ▸ valiantPoly_mono le_rfl hp0 hp1, h1 ▸ valiantPoly_mono hp0 hp1 le_rfl⟩

private theorem valiantPoly_iter_mem_unit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ valiantPoly^[k] p ∧ valiantPoly^[k] p ≤ 1 := by
  induction k with
  | zero => exact ⟨hp0, hp1⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact valiantPoly_mem_unit ih.1 ih.2

private theorem valiantPoly_iter_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (k : ℕ) :
    valiantPoly^[k] p ≤ valiantPoly^[k] q := by
  induction k with
  | zero => exact hpq
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact valiantPoly_mono (valiantPoly_iter_mem_unit hp (hpq.trans hq) k).1 ih
      (valiantPoly_iter_mem_unit (hp.trans hpq) hq k).2

private theorem valiantPoly_factor_ge {p : ℝ} (hlo : 379 / 1000 ≤ p) (hhi : p ≤ 385 / 1000) :
    (61 / 40 : ℝ) ≤ 1 + p * (1 - p) * (3 - pStar - p) := by
  have hpStar := pStar_bounds
  have hprod : (379 / 1000 : ℝ) * (621 / 1000) ≤ p * (1 - p) := by nlinarith
  have hlin : (2233 / 1000 : ℝ) ≤ 3 - pStar - p := by linarith
  have hpos : (0 : ℝ) ≤ (379 / 1000) * (621 / 1000) := by norm_num
  have hmul : (379 / 1000 : ℝ) * (621 / 1000) * (2233 / 1000) ≤ p * (1 - p) * (3 - pStar - p) :=
    mul_le_mul hprod hlin (by norm_num) (by nlinarith)
  linarith

private theorem valiantPoly_iter_above_of_gap {p δ : ℝ} {k : ℕ}
    (hp1 : p ≤ 1) (hδ : 0 ≤ δ) (hgap : pStar + δ ≤ p)
    (hamp : (1 / 250 : ℝ) ≤ (61 / 40 : ℝ) ^ k * δ) :
    (385 / 1000 : ℝ) ≤ valiantPoly^[k] p := by
  have hpStar := pStar_bounds
  have hp0 : 0 ≤ p := by linarith
  by_contra hlt
  push Not at hlt
  have hinv : ∀ j ≤ k, pStar + (61 / 40 : ℝ) ^ j * δ ≤ valiantPoly^[j] p := by
    intro j
    induction j with
    | zero => intro _; simpa using hgap
    | succ j ih =>
      intro hj
      have hjprev := ih (by omega)
      have hjmem := valiantPoly_iter_mem_unit hp0 hp1 j
      have hmono_k : valiantPoly^[j] p ≤ valiantPoly^[k] p := by
        have hstep1 : p ≤ valiantPoly p := by
          have := valiantPoly_sub_pStar p
          have hfac : 0 ≤ p * (1 - p) * (3 - pStar - p) :=
            mul_nonneg (mul_nonneg hp0 (by linarith)) (by linarith)
          nlinarith
        have hstepj : ∀ m, valiantPoly^[m] p ≤ valiantPoly^[m + 1] p := fun m => by
          rw [Function.iterate_succ_apply]
          exact valiantPoly_iter_mono hp0 hstep1 (valiantPoly_mem_unit hp0 hp1).2 m
        have hle_diff : ∀ d, valiantPoly^[j] p ≤ valiantPoly^[j + d] p := by
          intro d
          induction d with
          | zero => exact le_rfl
          | succ d ihd => exact ihd.trans (hstepj (j + d))
        have hjk : j + (k - j) = k := by omega
        exact hjk ▸ hle_diff (k - j)
      have hlo : (379 / 1000 : ℝ) ≤ valiantPoly^[j] p := by
        have : (0 : ℝ) ≤ (61 / 40 : ℝ) ^ j * δ := by positivity
        linarith
      have hhi : valiantPoly^[j] p ≤ 385 / 1000 := le_of_lt (hmono_k.trans_lt hlt)
      have hfac := valiantPoly_factor_ge hlo hhi
      have hsub := valiantPoly_sub_pStar (valiantPoly^[j] p)
      rw [Function.iterate_succ_apply']
      have hdiff_nn : 0 ≤ valiantPoly^[j] p - pStar := by
        have : (0 : ℝ) ≤ (61 / 40 : ℝ) ^ j * δ := by positivity
        linarith
      have hmul : (61 / 40 : ℝ) * ((61 / 40 : ℝ) ^ j * δ) ≤
          (valiantPoly^[j] p - pStar) * (1 + valiantPoly^[j] p * (1 - valiantPoly^[j] p) *
            (3 - pStar - valiantPoly^[j] p)) := by
        nlinarith
      rw [pow_succ']
      linarith
  have hk := hinv k le_rfl
  linarith

private theorem valiantPoly_iter_below_of_gap {p δ : ℝ} {k : ℕ}
    (hp0 : 0 ≤ p) (hδ : 0 ≤ δ) (hgap : p ≤ pStar - δ)
    (hamp : (1 / 250 : ℝ) ≤ (61 / 40 : ℝ) ^ k * δ) :
    valiantPoly^[k] p ≤ 379 / 1000 := by
  have hpStar := pStar_bounds
  have hp1 : p ≤ 1 := by linarith
  by_contra hgt
  push Not at hgt
  have hinv : ∀ j ≤ k, valiantPoly^[j] p ≤ pStar - (61 / 40 : ℝ) ^ j * δ := by
    intro j
    induction j with
    | zero => intro _; simpa using hgap
    | succ j ih =>
      intro hj
      have hjprev := ih (by omega)
      have hmono_k : valiantPoly^[k] p ≤ valiantPoly^[j] p := by
        have hstep1 : valiantPoly p ≤ p := by
          have := valiantPoly_sub_pStar p
          have hfac : 0 ≤ p * (1 - p) * (3 - pStar - p) :=
            mul_nonneg (mul_nonneg hp0 (by linarith)) (by linarith)
          nlinarith
        have hstepj : ∀ m, valiantPoly^[m + 1] p ≤ valiantPoly^[m] p := fun m => by
          rw [Function.iterate_succ_apply]
          exact valiantPoly_iter_mono (valiantPoly_mem_unit hp0 hp1).1 hstep1 hp1 m
        have hle_diff : ∀ d, valiantPoly^[j + d] p ≤ valiantPoly^[j] p := by
          intro d
          induction d with
          | zero => exact le_rfl
          | succ d ihd => exact (hstepj (j + d)).trans ihd
        have hjk : j + (k - j) = k := by omega
        exact hjk ▸ hle_diff (k - j)
      have hlo : (379 / 1000 : ℝ) ≤ valiantPoly^[j] p := le_of_lt (hgt.trans_le hmono_k)
      have hhi : valiantPoly^[j] p ≤ 385 / 1000 := by
        have : (0 : ℝ) ≤ (61 / 40 : ℝ) ^ j * δ := by positivity
        linarith
      have hfac := valiantPoly_factor_ge hlo hhi
      have hsub := valiantPoly_sub_pStar (valiantPoly^[j] p)
      rw [Function.iterate_succ_apply']
      have hdiff_nn : 0 ≤ pStar - valiantPoly^[j] p := by
        have : (0 : ℝ) ≤ (61 / 40 : ℝ) ^ j * δ := by positivity
        linarith
      have hmul : (61 / 40 : ℝ) * ((61 / 40 : ℝ) ^ j * δ) ≤
          (pStar - valiantPoly^[j] p) * (1 + valiantPoly^[j] p * (1 - valiantPoly^[j] p) *
            (3 - pStar - valiantPoly^[j] p)) := by
        nlinarith
      rw [pow_succ']
      linarith
  have hk := hinv k le_rfl
  linarith

/-! ### Constant-round escape (14 steps) and quadratic tail squaring -/

private theorem valiantPoly_iter_succ_le {p a b : ℝ} {k : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hk : valiantPoly^[k] p ≤ a) (ha1 : a ≤ 1) (hab : valiantPoly a ≤ b) :
    valiantPoly^[k + 1] p ≤ b := by
  rw [Function.iterate_succ_apply']
  exact (valiantPoly_mono (valiantPoly_iter_mem_unit hp0 hp1 k).1 hk ha1).trans hab

private theorem valiantPoly_iter_succ_ge {p a b : ℝ} {k : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hk : a ≤ valiantPoly^[k] p) (ha0 : 0 ≤ a) (hba : b ≤ valiantPoly a) :
    b ≤ valiantPoly^[k + 1] p := by
  rw [Function.iterate_succ_apply']
  exact hba.trans (valiantPoly_mono ha0 hk (valiantPoly_iter_mem_unit hp0 hp1 k).2)

private theorem valiantPoly_14_low {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 379 / 1000) :
    valiantPoly^[14] p ≤ 1 / 16 := by
  have hp1 : p ≤ 1 := by linarith
  have s := fun {k : ℕ} {a b : ℝ} (h : valiantPoly^[k] p ≤ a) (ha : a ≤ 1)
    (hb : valiantPoly a ≤ b) => valiantPoly_iter_succ_le hp0 hp1 h ha hb
  exact
    (s (s (s (s (s (s (s (s (s (s (s (s (s (s (k := 0) hp (b := 189 / 500)
      (by norm_num) (by norm_num [valiantPoly])) (b := 47 / 125)
      (by norm_num) (by norm_num [valiantPoly])) (b := 373 / 1000)
      (by norm_num) (by norm_num [valiantPoly])) (b := 369 / 1000)
      (by norm_num) (by norm_num [valiantPoly])) (b := 363 / 1000)
      (by norm_num) (by norm_num [valiantPoly])) (b := 177 / 500)
      (by norm_num) (by norm_num [valiantPoly])) (b := 17 / 50)
      (by norm_num) (by norm_num [valiantPoly])) (b := 319 / 1000)
      (by norm_num) (by norm_num [valiantPoly])) (b := 36 / 125)
      (by norm_num) (by norm_num [valiantPoly])) (b := 61 / 250)
      (by norm_num) (by norm_num [valiantPoly])) (b := 23 / 125)
      (by norm_num) (by norm_num [valiantPoly])) (b := 14 / 125)
      (by norm_num) (by norm_num [valiantPoly])) (b := 1 / 16)
      (by norm_num) (by norm_num [valiantPoly])) (b := 1 / 16)
      (by norm_num) (by norm_num [valiantPoly]))

private theorem valiantPoly_14_high {p : ℝ} (hp : 385 / 1000 ≤ p) (hp1 : p ≤ 1) :
    (15 / 16 : ℝ) ≤ valiantPoly^[14] p := by
  have hp0 : 0 ≤ p := by linarith
  have s := fun {k : ℕ} {a b : ℝ} (h : a ≤ valiantPoly^[k] p) (ha : 0 ≤ a)
    (hb : b ≤ valiantPoly a) => valiantPoly_iter_succ_ge hp0 hp1 h ha hb
  exact
    (s (s (s (s (s (s (s (s (s (s (s (s (s (s (k := 0) hp (b := 193 / 500)
      (by norm_num) (by norm_num [valiantPoly])) (b := 97 / 250)
      (by norm_num) (by norm_num [valiantPoly])) (b := 391 / 1000)
      (by norm_num) (by norm_num [valiantPoly])) (b := 79 / 200)
      (by norm_num) (by norm_num [valiantPoly])) (b := 401 / 1000)
      (by norm_num) (by norm_num [valiantPoly])) (b := 411 / 1000)
      (by norm_num) (by norm_num [valiantPoly])) (b := 213 / 500)
      (by norm_num) (by norm_num [valiantPoly])) (b := 449 / 1000)
      (by norm_num) (by norm_num [valiantPoly])) (b := 121 / 250)
      (by norm_num) (by norm_num [valiantPoly])) (b := 269 / 500)
      (by norm_num) (by norm_num [valiantPoly])) (b := 309 / 500)
      (by norm_num) (by norm_num [valiantPoly])) (b := 729 / 1000)
      (by norm_num) (by norm_num [valiantPoly])) (b := 429 / 500)
      (by norm_num) (by norm_num [valiantPoly])) (b := 15 / 16)
      (by norm_num) (by norm_num [valiantPoly]))

private theorem valiantPoly_iter_tail_low {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) (k : ℕ) :
    4 * valiantPoly^[k] p ≤ (1 / 4 : ℝ) ^ (2 ^ k) := by
  have hp1 : p ≤ 1 := by linarith
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]
    linarith
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    have hmem := valiantPoly_iter_mem_unit hp0 hp1 k
    set q := valiantPoly^[k] p
    have hstep : 4 * valiantPoly q ≤ (4 * q) ^ 2 := by
      unfold valiantPoly
      have h2 : (2 - q) ^ 2 ≤ 4 := by nlinarith [hmem.1, hmem.2]
      nlinarith [sq_nonneg q]
    exact hstep.trans (pow_le_pow_left₀ (by linarith [hmem.1]) ih 2)

private theorem valiantPoly_iter_tail_high {p : ℝ} (hp : 15 / 16 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    4 * (1 - valiantPoly^[k] p) ≤ (1 / 4 : ℝ) ^ (2 ^ k) := by
  have hp0 : 0 ≤ p := by linarith
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]
    linarith
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    have hmem := valiantPoly_iter_mem_unit hp0 hp1 k
    have hstep : 4 * (1 - valiantPoly (valiantPoly^[k] p)) ≤
        (4 * (1 - valiantPoly^[k] p)) ^ 2 := by
      have hid : 1 - valiantPoly (valiantPoly^[k] p) =
          2 * (1 - valiantPoly^[k] p) ^ 2 - (1 - valiantPoly^[k] p) ^ 4 := by
        unfold valiantPoly; ring
      rw [hid]
      have h4 : 0 ≤ (1 - valiantPoly^[k] p) ^ 4 := by positivity
      have h2 : 0 ≤ (1 - valiantPoly^[k] p) ^ 2 := by positivity
      linarith
    exact hstep.trans (pow_le_pow_left₀ (by linarith [hmem.2]) ih 2)

/-! ### Base distribution and parameter arithmetic for `n ≥ 2` -/

private theorem realizedProb_base {n M : ℕ} (hM : n ≤ M) (hMpos : 0 < M) :
    RealizedProb n 1 1 1 (fun x => (BitString.weight x : ℝ) / M) := by
  refine ⟨Fin M, inferInstance, ⟨⟨0, hMpos⟩⟩,
    fun ω => if h : ω.val < n then .input ⟨ω.val, h⟩ else const false, fun ω => ?_, fun x => ?_⟩
  · dsimp only
    split_ifs
    · simp
    · simp [leafSize_const, size_const, depth_const]
  · rw [Fintype.card_fin]
    congr 1
    norm_cast
    rw [BitString.weight]
    refine Finset.card_bij
      (fun ω hω => ⟨ω.val, by
        have hev := (Finset.mem_filter.mp hω).2
        dsimp only at hev
        by_contra hge
        simp [hge] at hev⟩) ?_ ?_ ?_
    · intro ω hω
      have hev := (Finset.mem_filter.mp hω).2
      dsimp only at hev
      have hlt : ω.val < n := by
        by_contra hge; simp [hge] at hev
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [hlt] using hev
    · intro ω₁ _ ω₂ _ heq
      exact Fin.ext (congrArg (Fin.val (n := n)) heq)
    · intro i hi
      refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hM⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.isLt, ↓reduceDIte,
        Formula.eval_input]
      exact (Finset.mem_filter.mp hi).2

private theorem majority_base_M_bounds {n : ℕ} (hn : 2 ≤ n) :
    let t : ℕ := (n + 1) / 2
    let M : ℕ := Nat.ceil (((2 * t - 1 : ℕ) : ℝ) / (2 * pStar))
    n ≤ M ∧ M ≤ 3 * n ∧
      (t : ℝ) - 1 / 2 ≤ (M : ℝ) * pStar ∧ (M : ℝ) * pStar < (t : ℝ) - 1 / 2 + pStar := by
  intro t M
  have hpStar := pStar_bounds
  have hpStar_pos : 0 < pStar := by linarith
  have h2t_le : 2 * t - 1 ≤ n := by simp only [t]; omega
  have hcast_t : ((2 * t - 1 : ℕ) : ℝ) = 2 * (t : ℝ) - 1 := by
    have : 1 ≤ 2 * t := by simp only [t]; omega
    rw [Nat.cast_sub this]
    push_cast
    ring
  have hM_ge_n : n ≤ M := by
    have hlt : ((n - 1 : ℕ) : ℝ) < ((2 * t - 1 : ℕ) : ℝ) / (2 * pStar) := by
      rw [lt_div_iff₀ (by positivity)]
      have h1 : ((n - 1 : ℕ) : ℝ) ≤ ((2 * t - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by simp only [t]; omega : n - 1 ≤ 2 * t - 1)
      have h2 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
      nlinarith
    have hnat : n - 1 < M := by exact_mod_cast (hlt.trans_le (Nat.le_ceil _))
    omega
  have hM_le_3n : M ≤ 3 * n := by
    have hceil_lt : (M : ℝ) < ((2 * t - 1 : ℕ) : ℝ) / (2 * pStar) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hdiv_le : ((2 * t - 1 : ℕ) : ℝ) / (2 * pStar) ≤ 2 * (n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : ((2 * t - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2t_le
      nlinarith
    have hMreal : (M : ℝ) < (3 * n : ℕ) := by cast_linarith [hn, hceil_lt, hdiv_le]
    exact le_of_lt (by exact_mod_cast hMreal : M < 3 * n)
  have hM_lo : (t : ℝ) - 1 / 2 ≤ (M : ℝ) * pStar := by
    have hmul := (div_le_iff₀ (by positivity)).mp
      (Nat.le_ceil (((2 * t - 1 : ℕ) : ℝ) / (2 * pStar)))
    change ((2 * t - 1 : ℕ) : ℝ) ≤ (M : ℝ) * (2 * pStar) at hmul
    rw [hcast_t] at hmul
    linarith
  have hM_hi : (M : ℝ) * pStar < (t : ℝ) - 1 / 2 + pStar := by
    have hpos2 : (0 : ℝ) < 2 * pStar := by positivity
    have hmul := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity :
      (0 : ℝ) ≤ ((2 * t - 1 : ℕ) : ℝ) / (2 * pStar))) hpos2
    change (M : ℝ) * (2 * pStar) < _ at hmul
    rw [add_mul, div_mul_cancel₀ _ hpos2.ne', one_mul, hcast_t] at hmul
    linarith
  exact ⟨hM_ge_n, hM_le_3n, hM_lo, hM_hi⟩

private theorem valiant_stage_rounds_bounds {n : ℕ} (hn : 2 ≤ n) :
    ∃ r₁ r₂ : ℕ,
      (n : ℝ) < (61 / 40 : ℝ) ^ r₁ ∧
      (4 : ℝ) ^ r₁ ≤ 4 * ((n + 1 : ℝ) ^ ((33 : ℝ) / 10)) ∧
      r₁ ≤ 2 * (Nat.log 2 (n + 1) + 1) ∧
      r₂ ≤ Nat.log 2 n + 1 ∧
      n + 1 ≤ 2 ^ r₂ ∧
      (4 : ℝ) ^ r₂ ≤ 4 * (n + 1 : ℝ) ^ (2 : ℝ) := by
  have hbound_r₁ : (n : ℝ) < (61 / 40 : ℝ) ^ (2 * (Nat.log 2 (n + 1) + 1)) := by
    have hlt_nat : n < 2 ^ (Nat.log 2 (n + 1) + 1) := by
      have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)
      omega
    have hlt_real : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) := by exact_mod_cast hlt_nat
    calc
      (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) := hlt_real
      _ ≤ ((61 / 40 : ℝ) ^ 2) ^ (Nat.log 2 (n + 1) + 1) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (61 / 40 : ℝ) ^ (2 * (Nat.log 2 (n + 1) + 1)) := by rw [← pow_mul]
  have hex : ∃ k : ℕ, (n : ℝ) < (61 / 40 : ℝ) ^ k := ⟨_, hbound_r₁⟩
  let r₁ : ℕ := Nat.find hex
  let r₂ : ℕ := Nat.clog 2 (n + 1)
  have hr₁_pow : (4 : ℝ) ^ r₁ ≤ 4 * ((n + 1 : ℝ) ^ ((33 : ℝ) / 10)) := by
    cases hr₁_eq : r₁ with
    | zero =>
      have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ ((33 : ℝ) / 10) :=
        Real.one_le_rpow (by linarith : (1 : ℝ) ≤ n + 1) (by norm_num)
      simp only [pow_zero]
      linarith
    | succ m =>
      have hm_le : (61 / 40 : ℝ) ^ m ≤ (n : ℝ) :=
        le_of_not_gt (Nat.find_min hex (show m < r₁ by omega))
      have h10 : ((4 : ℝ) ^ m) ^ 10 ≤ (n : ℝ) ^ 33 := by
        calc
          ((4 : ℝ) ^ m) ^ 10 = ((4 : ℝ) ^ 10) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
          _ ≤ ((61 / 40 : ℝ) ^ 33) ^ m := pow_le_pow_left₀ (by positivity) (by norm_num) m
          _ = ((61 / 40 : ℝ) ^ m) ^ 33 := by rw [← pow_mul, mul_comm, pow_mul]
          _ ≤ (n : ℝ) ^ 33 := pow_le_pow_left₀ (by positivity) hm_le 33
      have hrpow := Real.rpow_le_rpow (by positivity) h10 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      have hlhs : (((4 : ℝ) ^ m) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) = (4 : ℝ) ^ m := by
        rw [← Real.rpow_natCast ((4 : ℝ) ^ m) 10, ← Real.rpow_mul (by positivity)]
        norm_num
      have hrhs : ((n : ℝ) ^ (33 : ℕ)) ^ ((1 : ℝ) / 10) = (n : ℝ) ^ ((33 : ℝ) / 10) := by
        rw [← Real.rpow_natCast (n : ℝ) 33, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hlhs, hrhs] at hrpow
      have hn_le : (n : ℝ) ^ ((33 : ℝ) / 10) ≤ (n + 1 : ℝ) ^ ((33 : ℝ) / 10) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      rw [pow_succ']
      linarith
  have hr₂_le : r₂ ≤ Nat.log 2 n + 1 := by
    refine Nat.clog_le_of_le_pow ?_
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    omega
  have hr₂_pow : (4 : ℝ) ^ r₂ ≤ 4 * (n + 1 : ℝ) ^ (2 : ℝ) := by
    have h2r₂ : 2 ^ r₂ ≤ 2 * n := by
      calc
        2 ^ r₂ ≤ 2 ^ (Nat.log 2 n + 1) := Nat.pow_le_pow_right (by decide) hr₂_le
        _ = 2 * 2 ^ Nat.log 2 n := by rw [pow_succ']
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    have h2r₂_real : (2 : ℝ) ^ r₂ ≤ 2 * (n + 1 : ℝ) := by cast_linarith [h2r₂]
    have h4eq : (4 : ℝ) ^ r₂ = ((2 : ℝ) ^ r₂) ^ 2 := by
      rw [← pow_mul, mul_comm r₂ 2, pow_mul]
      norm_num
    rw [h4eq, show (n + 1 : ℝ) ^ (2 : ℝ) = (n + 1 : ℝ) ^ (2 : ℕ) from Real.rpow_two (n + 1 : ℝ)]
    have hsq := pow_le_pow_left₀ (by positivity) h2r₂_real 2
    linarith
  exact ⟨r₁, r₂, Nat.find_spec hex, hr₁_pow, Nat.find_min' hex hbound_r₁, hr₂_le,
    Nat.le_pow_clog (by decide : 1 < 2) (n + 1), hr₂_pow⟩

private theorem valiant_gap_of_diff {n M : ℕ} {diff : ℝ}
    (hn : 2 ≤ n) (hMpos : 0 < M) (hM_le_3n : M ≤ 3 * n) (hdiff : (1 / 10 : ℝ) ≤ diff) :
    1 / (30 * (n : ℝ)) ≤ diff / (M : ℝ) := by
  have hMreal_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have hM3n : (M : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hM_le_3n
  have hdiv : (1 / 10 : ℝ) / (M : ℝ) ≤ diff / (M : ℝ) :=
    div_le_div_of_nonneg_right hdiff hMreal_pos.le
  have h30 : (1 / (30 * (n : ℝ))) ≤ (1 / 10 : ℝ) / (M : ℝ) := by
    rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
    linarith
  exact h30.trans hdiv

private theorem valiant_pointwise_error_le {n M r₁ r₂ : ℕ} (hn : 2 ≤ n)
    (hM_ge_n : n ≤ M) (hM_le_3n : M ≤ 3 * n)
    (hM_lo : (((n + 1) / 2 : ℕ) : ℝ) - 1 / 2 ≤ (M : ℝ) * pStar)
    (hM_hi : (M : ℝ) * pStar < (((n + 1) / 2 : ℕ) : ℝ) - 1 / 2 + pStar)
    (hr₁_gt : (n : ℝ) < (61 / 40 : ℝ) ^ r₁) (hr₂_ge : n + 1 ≤ 2 ^ r₂) (x : BitString n) :
    let r := r₁ + 14 + r₂
    (if majority n x = true then 1 - valiantPoly^[r] ((BitString.weight x : ℝ) / M)
      else valiantPoly^[r] ((BitString.weight x : ℝ) / M)) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  intro r
  have hpStar := pStar_bounds
  have hMpos : 0 < M := by omega
  have hMreal_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  let p₀ : ℝ := (BitString.weight x : ℝ) / M
  have hp₀_nn : 0 ≤ p₀ := by positivity
  have hp₀_le1 : p₀ ≤ 1 := by
    have hwM : (BitString.weight x : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast ((BitString.weight_le_length x).trans hM_ge_n)
    exact (div_le_one hMreal_pos).mpr hwM
  have hamp : (1 / 250 : ℝ) ≤ (61 / 40 : ℝ) ^ r₁ * (1 / (30 * (n : ℝ))) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 : (1 / 30 : ℝ) = (n : ℝ) * (1 / (30 * (n : ℝ))) := by field_simp [hn_pos.ne']
    have h2 := mul_le_mul_of_nonneg_right hr₁_gt.le (by positivity : (0 : ℝ) ≤ 1 / (30 * (n : ℝ)))
    linarith
  have hsplit : valiantPoly^[r] p₀ =
      valiantPoly^[r₂] (valiantPoly^[14] (valiantPoly^[r₁] p₀)) := by
    rw [show r = r₂ + (14 + r₁) by simp only [r]; omega, Function.iterate_add_apply,
      Function.iterate_add_apply]
  have hpow_tail : (1 / 4 : ℝ) ^ (2 ^ r₂) ≤ 4 * (1 / 2 : ℝ) ^ (n + 1) := by
    have h1 : (1 / 4 : ℝ) ^ (2 ^ r₂) = (1 / 2 : ℝ) ^ (2 * 2 ^ r₂) := by
      rw [pow_mul]
      norm_num
    have h3 : (1 / 2 : ℝ) ^ (2 * 2 ^ r₂) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [h1]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]
  cases hmaj : majority n x with
  | true =>
    simp only [↓reduceIte]
    have hw : (n + 1) / 2 ≤ BitString.weight x := majority_eq_true_iff.mp hmaj
    have hdiff : (1 / 10 : ℝ) ≤ (BitString.weight x : ℝ) - (M : ℝ) * pStar := by
      cast_linarith [hw, hM_hi, hpStar.2]
    have hgap : pStar + 1 / (30 * (n : ℝ)) ≤ p₀ := by
      have hdiv := valiant_gap_of_diff hn hMpos hM_le_3n hdiff
      have hsub : p₀ - pStar = ((BitString.weight x : ℝ) - (M : ℝ) * pStar) / (M : ℝ) := by
        simp only [p₀]
        field_simp [hMreal_pos.ne']
      linarith
    have hst1 := valiantPoly_iter_above_of_gap hp₀_le1 (by positivity) hgap hamp
    have hst2 := valiantPoly_14_high hst1 (valiantPoly_iter_mem_unit hp₀_nn hp₀_le1 r₁).2
    have hst3 := valiantPoly_iter_tail_high hst2
      (valiantPoly_iter_mem_unit (valiantPoly_iter_mem_unit hp₀_nn hp₀_le1 r₁).1
        (valiantPoly_iter_mem_unit hp₀_nn hp₀_le1 r₁).2 14).2 r₂
    rw [hsplit]
    linarith
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hw : BitString.weight x + 1 ≤ (n + 1) / 2 := by
      have hnot : ¬ (n + 1) / 2 ≤ BitString.weight x := fun hle => by
        have := majority_eq_true_iff.mpr hle
        rw [hmaj] at this
        exact Bool.noConfusion this
      omega
    have hdiff : (1 / 10 : ℝ) ≤ (M : ℝ) * pStar - (BitString.weight x : ℝ) := by
      cast_linarith [hw, hM_lo]
    have hgap : p₀ ≤ pStar - 1 / (30 * (n : ℝ)) := by
      have hdiv := valiant_gap_of_diff hn hMpos hM_le_3n hdiff
      have hsub : pStar - p₀ = ((M : ℝ) * pStar - (BitString.weight x : ℝ)) / (M : ℝ) := by
        simp only [p₀]
        field_simp [hMreal_pos.ne']
      linarith
    have hst1 := valiantPoly_iter_below_of_gap hp₀_nn (by positivity) hgap hamp
    have hst2 := valiantPoly_14_low (valiantPoly_iter_mem_unit hp₀_nn hp₀_le1 r₁).1 hst1
    have hst3 := valiantPoly_iter_tail_low
      (valiantPoly_iter_mem_unit (valiantPoly_iter_mem_unit hp₀_nn hp₀_le1 r₁).1
        (valiantPoly_iter_mem_unit hp₀_nn hp₀_le1 r₁).2 14).1 hst2 r₂
    rw [hsplit]
    linarith

private theorem exists_monotoneFormula_majority_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ F : Formula signature n,
      F.Computes interpretation (majority n) ∧
      (F.leafSize : ℝ) ≤ (4 ^ 16 : ℕ) * ((n + 1 : ℝ) ^ ((53 : ℝ) / 10)) ∧
      (F.size : ℝ) ≤ 2 * (4 ^ 16 : ℕ) * ((n + 1 : ℝ) ^ ((53 : ℝ) / 10)) ∧
      F.depth ≤ 35 * (Nat.log 2 (n + 1) + 1) := by
  classical
  let M : ℕ := Nat.ceil (((2 * ((n + 1) / 2) - 1 : ℕ) : ℝ) / (2 * pStar))
  obtain ⟨hM_ge_n, hM_le_3n, hM_lo, hM_hi⟩ := majority_base_M_bounds hn
  have hMpos : 0 < M := by omega
  obtain ⟨r₁, r₂, hr₁_gt, hr₁_pow, hr₁_le, hr₂_le, hr₂_ge, hr₂_pow⟩ :=
    valiant_stage_rounds_bounds hn
  let r : ℕ := r₁ + 14 + r₂
  have hreal := (realizedProb_base hM_ge_n hMpos).iterValiant r
  have hfail : ∑ x : BitString n,
      (if majority n x = true then 1 - valiantPoly^[r] ((BitString.weight x : ℝ) / M)
        else valiantPoly^[r] ((BitString.weight x : ℝ) / M)) < 1 := by
    calc
      ∑ x : BitString n, _ ≤ ∑ _ : BitString n, (1 / 2 : ℝ) ^ (n + 1) :=
        Finset.sum_le_sum fun x _ =>
          valiant_pointwise_error_le hn hM_ge_n hM_le_3n hM_lo hM_hi hr₁_gt hr₂_ge x
      _ = (Fintype.card (BitString n) : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n + 1) := by
        rw [Fintype.card_pi]
        simp
      _ = 1 / 2 := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]
        norm_num
      _ < 1 := by norm_num
  obtain ⟨F, hFcomp, hFleaf, hFsize, hFdepth⟩ := hreal.exists_computes hfail
  have h4r : (4 : ℝ) ^ r ≤ (4 ^ 16 : ℕ) * ((n + 1 : ℝ) ^ ((53 : ℝ) / 10)) := by
    have hsplit4 : (4 : ℝ) ^ r = (4 : ℝ) ^ 14 * ((4 : ℝ) ^ r₁ * (4 : ℝ) ^ r₂) := by
      simp only [r, pow_add]
      ring
    have hmul := mul_le_mul hr₁_pow hr₂_pow (by positivity) (by positivity)
    have hrpow_add : (n + 1 : ℝ) ^ ((33 : ℝ) / 10) * (n + 1 : ℝ) ^ (2 : ℝ) =
        (n + 1 : ℝ) ^ ((53 : ℝ) / 10) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < n + 1)]
      norm_num
    have h416 : ((4 ^ 16 : ℕ) : ℝ) = (4 : ℝ) ^ 14 * 16 := by norm_num
    rw [hsplit4, h416]
    calc
      (4 : ℝ) ^ 14 * ((4 : ℝ) ^ r₁ * (4 : ℝ) ^ r₂)
          ≤ (4 : ℝ) ^ 14 * ((4 * (n + 1 : ℝ) ^ ((33 : ℝ) / 10)) * (4 * (n + 1 : ℝ) ^ (2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (4 : ℝ) ^ 14 * 16 * ((n + 1 : ℝ) ^ ((33 : ℝ) / 10) * (n + 1 : ℝ) ^ (2 : ℝ)) := by ring
      _ = (4 : ℝ) ^ 14 * 16 * (n + 1 : ℝ) ^ ((53 : ℝ) / 10) := by rw [hrpow_add]
  have hlog_mono : Nat.log 2 n ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (Nat.le_succ n)
  refine ⟨F, hFcomp, ?_, ?_, ?_⟩
  · exact (show (F.leafSize : ℝ) ≤ (4 : ℝ) ^ r by exact_mod_cast hFleaf).trans h4r
  · have h2le : F.size ≤ 2 * 4 ^ r := hFsize.trans (Nat.sub_le _ _)
    cast_linarith [h2le, h4r]
  · calc
      F.depth ≤ 2 * r + 1 := hFdepth
      _ = 2 * (r₁ + 14 + r₂) + 1 := rfl
      _ ≤ 2 * (2 * (Nat.log 2 (n + 1) + 1) + 14 + (Nat.log 2 (n + 1) + 1)) + 1 := by omega
      _ ≤ 35 * (Nat.log 2 (n + 1) + 1) := by omega

/-! ### Headline theorems -/

/-- **Valiant (1984) `O(n^{5.3})` monotone formula for majority** [Valiant1984Majority]:
there exist universal constants `C, C' : ℕ` such that for every `n : ℕ`, the `n`-bit majority
function is computed by a fan-in-two monotone formula of leaf size at most
`C * (n + 1) ^ (53 / 10)`, gate count at most `2 * C * (n + 1) ^ (53 / 10)`, and depth at most
`C' * (⌊log₂ (n + 1)⌋ + 1)`. -/
theorem exists_monotoneFormula_majority :
    ∃ (C C' : ℕ), ∀ n : ℕ, ∃ F : Formula signature n,
      F.Computes interpretation (majority n) ∧
      (F.leafSize : ℝ) ≤ C * ((n + 1 : ℝ) ^ ((53 : ℝ) / 10)) ∧
      (F.size : ℝ) ≤ 2 * C * ((n + 1 : ℝ) ^ ((53 : ℝ) / 10)) ∧
      F.depth ≤ C' * (Nat.log 2 (n + 1) + 1) := by
  refine ⟨4 ^ 16, 35, fun n => ?_⟩
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · interval_cases n
    · refine ⟨const true, fun x => ?_, ?_, ?_, ?_⟩
      · simp [majority, threshold]
      · simp only [leafSize_const, Nat.cast_zero]; positivity
      · simp only [size_const, Nat.cast_one, Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
        norm_num
      · simp [depth_const]
    · refine ⟨.input 0, fun x => ?_, ?_, ?_, ?_⟩
      · rw [Formula.eval_input, Bool.eq_iff_iff, majority_eq_true_iff]
        have h1 : (1 + 1) / 2 = 1 := rfl
        rw [h1, BitString.weight, Finset.one_le_card]
        constructor
        · intro hx; exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
        · rintro ⟨i, hi⟩
          rw [Subsingleton.elim i 0] at hi
          exact (Finset.mem_filter.mp hi).2
      · simp only [Formula.leafSize_input, Nat.cast_one]
        have h1 : (1 : ℝ) ≤ (1 + 1 : ℝ) ^ ((53 : ℝ) / 10) :=
          Real.one_le_rpow (by norm_num) (by norm_num)
        have hC : (1 : ℝ) ≤ ((4 ^ 16 : ℕ) : ℝ) := by norm_num
        nlinarith
      · simp only [Formula.size_input, Nat.cast_zero]; positivity
      · simp
  · exact exists_monotoneFormula_majority_of_two_le hge

/-- **Monotone `NC¹` formula depth for majority** [Valiant1984Majority]:
`eformulaDepth (majority n) ≤ C' * (⌊log₂ (n + 1)⌋ + 1)` for a universal constant `C'`. -/
theorem eformulaDepth_majority_le :
    ∃ C' : ℕ, ∀ n : ℕ, eformulaDepth (majority n) ≤ C' * (Nat.log 2 (n + 1) + 1) := by
  obtain ⟨_, C', hmaj⟩ := exists_monotoneFormula_majority
  refine ⟨C', fun n => ?_⟩
  obtain ⟨F, hFcomp, -, -, hFdepth⟩ := hmaj n
  have hle1 : eformulaDepth (majority n) ≤ (F.depthWith binaryCost : ℕ∞) :=
    Formula.minDepthWith_le hFcomp
  have hle2 : F.depthWith binaryCost ≤ F.depth :=
    F.depthWith_le_depth fun op => by cases op <;> simp
  exact hle1.trans (by exact_mod_cast hle2.trans hFdepth)

/-- **Majority lies in non-uniform monotone `NC¹` (`mNC¹`)** [Valiant1984Majority]. -/
theorem majority_mem_MonotoneNC_one : Language.ofSlices majority ∈ MonotoneNC 1 := by
  obtain ⟨C, C', hmaj⟩ := exists_monotoneFormula_majority
  refine Boolean.PolylogDepth.mem_iff.2
    ⟨2 * C', fun n => 2 * C * (n + 1) ^ 6, by fun_prop, fun n => ?_⟩
  obtain ⟨F, hFcomp, -, hFsize, hFdepth⟩ := hmaj n
  refine ⟨F.toCircuit, Language.slice_ofSlices majority n ▸ hFcomp.toCircuit, ?_, ?_⟩
  · have hlog : Nat.log 2 (n + 1) + 1 ≤ 2 * (Nat.log 2 n + 1) := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · decide
      · have h1 : Nat.log 2 (n + 1) ≤ Nat.log 2 (2 * n) := Nat.log_mono_right (by omega)
        have h2 : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
          rw [mul_comm, Nat.log_mul_base (by decide : 1 < 2) (by omega)]
        omega
    calc
      F.toCircuit.depth ≤ F.depth := F.depth_toCircuit_le
      _ ≤ C' * (Nat.log 2 (n + 1) + 1) := hFdepth
      _ ≤ C' * (2 * (Nat.log 2 n + 1)) := Nat.mul_le_mul_left C' hlog
      _ = 2 * C' * (Nat.log 2 n + 1) ^ 1 := by ring
  · rw [Formula.size_toCircuit]
    have hle : (n + 1 : ℝ) ^ ((53 : ℝ) / 10) ≤ (n + 1 : ℝ) ^ ((6 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ n + 1) (by norm_num)
    have hcast : (F.size : ℝ) ≤ ((2 * C * (n + 1) ^ 6 : ℕ) : ℝ) := by
      push_cast
      calc
        (F.size : ℝ) ≤ 2 * (C : ℝ) * (n + 1 : ℝ) ^ ((53 : ℝ) / 10) := hFsize
        _ ≤ 2 * (C : ℝ) * (n + 1 : ℝ) ^ ((6 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 2 * (C : ℝ) * (n + 1 : ℝ) ^ (6 : ℕ) := by rw [Real.rpow_natCast]
    exact_mod_cast hcast

end Cslib.Circuits.Monotone
