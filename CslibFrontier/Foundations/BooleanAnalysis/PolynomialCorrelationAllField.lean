/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialCorrelation
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
import CslibFrontier.Foundations.BooleanAnalysis.Majority
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.LinearAlgebra.Interpolation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential correlation bounds for polynomials over arbitrary fields

This module proves the all-field exponential correlation bound of Chattopadhyay, Hatami, Lee,
Lovett, Tal, and Viola ([CHLLTV2026], ECCC `TR26-208` Rev. 1; clean-room formalization after the
public ECCC abstract, locator not verified at source): for every field `F` (of any characteristic,
including `char F = 0` and all odd primes `p`, extending the characteristic-`2` bound in
`CslibFrontier/Foundations/BooleanAnalysis/PolynomialCorrelation.lean`), every odd block length
`ℓ = 2 m + 1`, and every function `P ∈ lowDegree F (Fin (k * ℓ)) d`, the XOR of `k` block
majorities `xorMajority k ℓ` agrees with `P` on at most
`2 ^ (k * ℓ - 1) + (1 / 2) * (4 * d / √ℓ) ^ k * 2 ^ (k * ℓ)` inputs (without even requiring `P` to
be `{0, 1}`-valued), and every Boolean-valued degree-`≤ d` polynomial over `F` has `±1` correlation
at most `(4 * d / √ℓ) ^ k` with `xorMajority k ℓ`.

The proof combines both characteristic regimes:

1. **Characteristic `2` (`(2 : F) = 0`):**
   Delegates directly to the characteristic-`2` theorem
   `Cslib.BitString.two_mul_card_agree_xorMajority_le`, which holds over every field `F` with
   `CharP F 2` and preserves the sharper middle band `m < #A + d` (and `(2 d / √ℓ) ^ k`
   correlation bound in `Cslib.BitString.abs_expect_signVal_xorMajority_mul_signVal_le`).
2. **Characteristic `≠ 2` (`(2 : F) ≠ 0`):**
   Switching to `±1` signs `sMaj y = 1 - 2 · bitVal F (majority (2 * m + 1) y) ∈ {-1, 1} ⊆ F`
   turns `xorMajority` into the multiplicative product `H x = ∏ i, sMaj (block x i)`. On the
   agreement set `E = {x | P x = bitVal F (xorMajority k (2 * m + 1) x)}`, the degree-`≤ d`
   function `Q = 1 - 2 · P` equals `H`, so every `h`-basis generator `genMul (A, b)` agrees on `E`
   with `Q * genMul (A, !b)`. Assigning the shifted natural-number block weight
   `blockWt m d A_j = 2 * #A_j + if #A_j + 2 * d ≤ m then 2 * d + 1 else 0`, multiplying
   `genMul (A, !b)` by any monomial `x_T` (`#T ≤ d`) either preserves the set of low blocks
   `Low(A) = {j | #A_j + 2 * d ≤ m}` and their flags, or strictly decreases the total weight
   `∑ j, blockWt m d (A j)`. Strong induction on weight shows the restricted `h`-basis (with the
   first low block's flag unset) spans all functions on `E`, yielding
   `2 * #E ≤ 2 ^ (k * ℓ) + (2 * #{A | #A ≤ m ∧ m < #A + 2 * d}) ^ k` and correlation at most
   `(4 * d / √ℓ) ^ k`.

## Main results

* `Cslib.BitString.two_mul_card_agree_xorMajority_le_allField`: combinatorial half-plus-band
  agreement bound for arbitrary `P ∈ lowDegree F (Fin (k * (2 * m + 1))) d` over any field `F`.
* `Cslib.BitString.real_agree_xorMajority_le_allField`: analytic agreement ceiling
  `1 / 2 + (1 / 2) * (4 * d / √ℓ) ^ k` for odd `ℓ` over any field `F` (without assuming `P` is
  Boolean-valued).
* `Cslib.BitString.abs_expect_signVal_xorMajority_mul_signVal_le_allField`: `(4 * d / √ℓ) ^ k`
  correlation bound for odd `ℓ` and Boolean functions of degree `≤ d` over any field `F`.
* `Cslib.BitString.abs_expect_signVal_xorMajority_mul_mvPolynomial_le`: `MvPolynomial` formulation,
  also for odd `ℓ`.
* `Cslib.BitString.card_filter_xorMajority_eq`: exact balancedness of `xorMajority k (2 * m + 1)`
  for `k ≥ 1`.

## References

* [E. Chattopadhyay, P. Hatami, C. H. Lee, S. Lovett, A. Tal, E. Viola, *Exponential Correlation
  Bounds for Polynomials*][CHLLTV2026]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

/-! ### 1. Multi-block product span helper -/

section ProductSpan

variable {F : Type*} [Field F] {k m : ℕ}

/-- Products of block functions in a family of per-block spans lie in the span of products. -/
private theorem prod_mem_span_of_forall_mem_span {ι : Type*}
    (atom : Fin k → ι → BitString (2 * m + 1) → F)
    (P : Fin k → Set ι)
    {f : Fin k → BitString (2 * m + 1) → F}
    (hf : ∀ i, f i ∈ Submodule.span F (atom i '' P i)) :
    (fun x : BitString (k * (2 * m + 1)) => ∏ i : Fin k, f i (block x i)) ∈
      Submodule.span F
        ((fun a : Fin k → ι => fun x : BitString (k * (2 * m + 1)) =>
            ∏ i : Fin k, atom i (a i) (block x i)) '' {a | ∀ i, a i ∈ P i}) := by
  classical
  let V := Submodule.span F
    ((fun a : Fin k → ι => fun x : BitString (k * (2 * m + 1)) =>
        ∏ i : Fin k, atom i (a i) (block x i)) '' {a | ∀ i, a i ∈ P i})
  have haux : ∀ (s : Finset (Fin k)) (a : Fin k → ι), (∀ i ∉ s, a i ∈ P i) →
      (fun x : BitString (k * (2 * m + 1)) =>
        (∏ i ∈ s, f i (block x i)) * ∏ i ∈ sᶜ, atom i (a i) (block x i)) ∈ V := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro a ha
      refine Submodule.subset_span ⟨a, fun i => ha i (notMem_empty i), funext fun x => ?_⟩
      simp only [prod_empty, one_mul, compl_empty]
    | insert i s hi ih =>
      intro a ha
      let L : (BitString (2 * m + 1) → F) →ₗ[F] (BitString (k * (2 * m + 1)) → F) :=
        LinearMap.mulRight F
            (fun x => (∏ j ∈ s, f j (block x j)) *
              ∏ j ∈ (insert i s)ᶜ, atom j (a j) (block x j)) ∘ₗ
          LinearMap.funLeft F F (fun x : BitString (k * (2 * m + 1)) => block x i)
      suffices hle : Submodule.span F (atom i '' P i) ≤ V.comap L by
        have hmem : L (f i) ∈ V := hle (hf i)
        have heq : (fun x : BitString (k * (2 * m + 1)) =>
            (∏ j ∈ insert i s, f j (block x j)) *
              ∏ j ∈ (insert i s)ᶜ, atom j (a j) (block x j)) = L (f i) := by
          funext x
          simp only [L, LinearMap.comp_apply, LinearMap.mulRight_apply, Pi.mul_apply,
            LinearMap.funLeft_apply, prod_insert hi, mul_assoc]
        exact heq ▸ hmem
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, hc, rfl⟩
      have ha' : ∀ j ∉ s, Function.update a i c j ∈ P j := fun j hj => by
        by_cases hji : j = i
        · subst hji; simpa only [Function.update_self] using hc
        · rw [Function.update_of_ne hji]
          exact ha j (by simp only [mem_insert, hji, hj, or_self, not_false_eq_true])
      have hrec := ih (Function.update a i c) ha'
      change L (atom i c) ∈ V
      have heq : L (atom i c) = (fun x : BitString (k * (2 * m + 1)) =>
          (∏ j ∈ s, f j (block x j)) *
            ∏ j ∈ sᶜ, atom j (Function.update a i c j) (block x j)) := by
        funext x
        simp only [L, LinearMap.comp_apply, LinearMap.mulRight_apply, Pi.mul_apply,
          LinearMap.funLeft_apply]
        have hsc : i ∈ sᶜ := mem_compl.mpr hi
        have herase : sᶜ.erase i = (insert i s)ᶜ := by
          ext j; simp only [mem_erase, mem_compl, mem_insert, not_or]
        rw [← mul_prod_erase sᶜ _ hsc, herase, Function.update_self]
        have hprod : ∏ j ∈ (insert i s)ᶜ, atom j (Function.update a i c j) (block x j) =
            ∏ j ∈ (insert i s)ᶜ, atom j (a j) (block x j) :=
          prod_congr rfl fun j hj => by
            have hji : j ≠ i := fun h => by
              rw [h, mem_compl] at hj; exact hj (mem_insert_self i s)
            rw [Function.update_of_ne hji]
        rw [hprod]
        ring
      exact heq ▸ hrec
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨c₀⟩⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine Submodule.subset_span ⟨Fin.elim0, fun i => Fin.elim0 i, funext fun x => ?_⟩
      simp
    · have hf0 : f ⟨0, hk⟩ = 0 := by
        have hP0 : P ⟨0, hk⟩ = ∅ := Set.eq_empty_of_forall_notMem fun c _ => hι.false c
        have := hf ⟨0, hk⟩
        simpa only [hP0, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] using this
      have hprod0 : (fun x : BitString (k * (2 * m + 1)) => ∏ i : Fin k, f i (block x i)) = 0 := by
        funext x
        exact prod_eq_zero (mem_univ ⟨0, hk⟩) (by rw [hf0]; rfl)
      rw [hprod0]
      exact zero_mem V
  · simpa only [compl_univ, prod_empty, mul_one] using
      haux univ (fun _ => c₀) (fun i hi => absurd (mem_univ i) hi)

end ProductSpan

/-! ### 2. Characteristic `≠ 2` (`(2 : F) ≠ 0`): multiplicative `h`-basis and shifted weight -/

section CharNeTwoField

variable {F : Type*} [Field F] {k m d : ℕ}

/-- Sign-valued majority `sMaj y = 1 - 2 · bitVal F (majority (2 * m + 1) y) ∈ {-1, 1} ⊆ F`. -/
private def sMaj (y : BitString (2 * m + 1)) : F :=
  if majority (2 * m + 1) y then -1 else 1

private theorem sMaj_mul_self (y : BitString (2 * m + 1)) :
    (sMaj y : F) * sMaj y = 1 := by
  unfold sMaj; cases majority (2 * m + 1) y <;> simp

/-- `h`-basis single-block atom `sMaj^{c.2} · x^{c.1}` over `F`. -/
private def atomMul (c : Finset (Fin (2 * m + 1)) × Bool) : BitString (2 * m + 1) → F :=
  (if c.2 then sMaj else 1) * monomial F c.1

/-- `h`-basis product generator `∏ i, atomMul (a i) (block x i)`. -/
private def genMul (a : Fin k → Finset (Fin (2 * m + 1)) × Bool)
    (x : BitString (k * (2 * m + 1))) : F :=
  ∏ i, atomMul (a i) (block x i)

/-- Low-degree block predicate `#A + 2 * d ≤ m`. -/
private def isLowBlock (m d : ℕ) (A : Finset (Fin (2 * m + 1))) : Prop :=
  #A + 2 * d ≤ m

private instance (m d : ℕ) : DecidablePred (isLowBlock m d) :=
  fun A => inferInstanceAs (Decidable (#A + 2 * d ≤ m))

/-- Shifted non-negative weight of a block (equivalent to `2 #A - (2 d + 1) · 1_{High(A)}`). -/
private def blockWt (m d : ℕ) (A : Finset (Fin (2 * m + 1))) : ℕ :=
  2 * #A + if isLowBlock m d A then 2 * d + 1 else 0

/-- Total shifted weight of a multi-block generator `a`. -/
private def totalWt (m d : ℕ) (a : Fin k → Finset (Fin (2 * m + 1)) × Bool) : ℕ :=
  ∑ i : Fin k, blockWt m d (a i).1

/-- Sign-valued majority decomposition: when `(2 : F) ≠ 0`, every function on `2 * m + 1` bits lies
in the `F`-span of `{ atomMul c | #c.1 ≤ m }`. -/
private theorem mem_span_atomMul (h2 : (2 : F) ≠ 0) (f : BitString (2 * m + 1) → F) :
    f ∈ Submodule.span F (atomMul '' {c : Finset (Fin (2 * m + 1)) × Bool | #c.1 ≤ m}) := by
  obtain ⟨q, hq, r, hr, hf⟩ := exists_eq_add_majority_mul (R := F) f
  have hbit_eq : ∀ y : BitString (2 * m + 1),
      bitVal F (majority (2 * m + 1) y) = (2 : F)⁻¹ * (1 - sMaj y) := fun y => by
    unfold sMaj
    cases majority (2 * m + 1) y
    · simp [bitVal]
    · simp only [bitVal_true, ↓reduceIte, sub_neg_eq_add]
      rw [show (1 : F) + 1 = 2 by ring, inv_mul_cancel₀ h2]
  have hf' : f = (q + (2 : F)⁻¹ • r) + (-(2 : F)⁻¹) • ((sMaj : BitString (2 * m + 1) → F) * r) := by
    funext y
    simp only [hf y, hbit_eq y, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  have hlow : lowDegree F (Fin (2 * m + 1)) m ≤
      Submodule.span F (atomMul '' {c : Finset (Fin (2 * m + 1)) × Bool | #c.1 ≤ m}) :=
    Submodule.span_le.2 fun ⦃_⦄ ⟨A, hA, hAx⟩ => hAx ▸ Submodule.subset_span
      ⟨(A, false), hA, by simp [atomMul]⟩
  have hsmaj : lowDegree F (Fin (2 * m + 1)) m ≤
      (Submodule.span F (atomMul '' {c : Finset (Fin (2 * m + 1)) × Bool | #c.1 ≤ m})).comap
        (LinearMap.mulLeft F (sMaj : BitString (2 * m + 1) → F)) :=
    Submodule.span_le.2 fun ⦃_⦄ ⟨A, hA, hAx⟩ => hAx ▸ Submodule.subset_span
      ⟨(A, true), hA, by simp [atomMul]⟩
  rw [hf']
  exact add_mem (hlow (add_mem hq (Submodule.smul_mem _ _ hr)))
    (Submodule.smul_mem _ _ (hsmaj hr))

/-- **Single-block multiplication dichotomy**: multiplying `atomMul c` (`#c.1 ≤ m`) by a monomial
`monomial F T` (`#T ≤ d`) lands in the span of `atomMul c'` (`#c'.1 ≤ m`) where every term either
preserves `isLowBlock m d` (and preserves the flag on low blocks) with `blockWt` rising by at most
`2 * #T`, OR satisfies `blockWt c'.1 + (2 * d + 1) ≤ blockWt c.1 + 2 * #T`. -/
private theorem monomial_mul_atomMul_mem (h2 : (2 : F) ≠ 0)
    (c : Finset (Fin (2 * m + 1)) × Bool)
    {T : Finset (Fin (2 * m + 1))} (hT : #T ≤ d) :
    monomial F T * atomMul c ∈
      Submodule.span F (atomMul '' {c' : Finset (Fin (2 * m + 1)) × Bool |
        #c'.1 ≤ m ∧
        ((isLowBlock m d c'.1 = isLowBlock m d c.1 ∧
            (isLowBlock m d c.1 → c'.2 = c.2) ∧
            blockWt m d c'.1 ≤ blockWt m d c.1 + 2 * #T) ∨
          blockWt m d c'.1 + (2 * d + 1) ≤ blockWt m d c.1 + 2 * #T)}) := by
  by_cases hov : #c.1 + #T ≤ m
  · have heq : monomial F T * atomMul c = atomMul (c.1 ∪ T, c.2) := by
      funext y
      simp only [atomMul, Pi.mul_apply]
      rw [← mul_assoc, mul_comm (monomial F T y), mul_assoc, ← Pi.mul_apply, monomial_mul,
        union_comm]
    rw [heq]
    have hcard_le : #(c.1 ∪ T) ≤ #c.1 + #T := card_union_le c.1 T
    have hcard_ge : #c.1 ≤ #(c.1 ∪ T) := card_le_card subset_union_left
    refine Submodule.subset_span ⟨(c.1 ∪ T, c.2), ⟨hcard_le.trans hov, ?_⟩, rfl⟩
    by_cases hlow : isLowBlock m d c.1
    · by_cases hlow' : isLowBlock m d (c.1 ∪ T)
      · left
        refine ⟨by simp [hlow, hlow'], fun _ => rfl, ?_⟩
        simp only [blockWt, hlow, hlow', ↓reduceIte]
        omega
      · right
        simp only [blockWt, hlow, hlow', ↓reduceIte, add_zero]
        omega
    · have hlow' : ¬isLowBlock m d (c.1 ∪ T) := by
        simp only [isLowBlock] at hlow ⊢; omega
      left
      refine ⟨by simp [hlow, hlow'], fun h => absurd h hlow, ?_⟩
      simp only [blockWt, hlow, hlow', ↓reduceIte, add_zero]
      omega
  · push Not at hov
    have hhigh : ¬isLowBlock m d c.1 := by simp only [isLowBlock]; omega
    have hmem := mem_span_atomMul (F := F) (m := m) h2 (monomial F T * atomMul c)
    have hsub : {c' : Finset (Fin (2 * m + 1)) × Bool | #c'.1 ≤ m} ⊆
        {c' : Finset (Fin (2 * m + 1)) × Bool | #c'.1 ≤ m ∧
          ((isLowBlock m d c'.1 = isLowBlock m d c.1 ∧
              (isLowBlock m d c.1 → c'.2 = c.2) ∧
              blockWt m d c'.1 ≤ blockWt m d c.1 + 2 * #T) ∨
            blockWt m d c'.1 + (2 * d + 1) ≤ blockWt m d c.1 + 2 * #T)} := by
      intro c' (hc' : #c'.1 ≤ m)
      refine ⟨hc', ?_⟩
      by_cases hlow' : isLowBlock m d c'.1
      · right
        have hlow'_le : #c'.1 + 2 * d ≤ m := hlow'
        simp only [blockWt, hhigh, hlow', ↓reduceIte, add_zero]
        omega
      · left
        refine ⟨by simp [hhigh, hlow'], fun h => absurd h hhigh, ?_⟩
        simp only [blockWt, hhigh, hlow', ↓reduceIte, add_zero]
        omega
    exact Submodule.span_mono (Set.image_mono hsub) hmem

/-- Partitioning a subset `S` of `k` blocks of length `ℓ` by block preserves total size and factors
`monomial F S` as a product of block monomials. -/
private theorem blockSlice_card_and_monomial {ℓ : ℕ} (S : Finset (Fin (k * ℓ))) :
    (∑ i : Fin k, #(univ.filter fun j : Fin ℓ => finProdFinEquiv (i, j) ∈ S) = #S) ∧
      ∀ x : BitString (k * ℓ),
        monomial F S x =
          ∏ i : Fin k,
            monomial F (univ.filter fun j : Fin ℓ => finProdFinEquiv (i, j) ∈ S) (block x i) := by
  have hfs (v : Fin (k * ℓ)) :
      finProdFinEquiv ((finProdFinEquiv.symm v).1, (finProdFinEquiv.symm v).2) = v :=
    finProdFinEquiv.apply_symm_apply v
  refine ⟨?_, fun x => ?_⟩
  · rw [← card_sigma]
    refine (card_nbij' (fun v => Sigma.mk (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2)
      (fun p => finProdFinEquiv (p.1, p.2))
      (fun v hv => by
        simpa only [mem_coe, mem_sigma, mem_univ, true_and, mem_filter, hfs] using hv)
      (fun p hp => by simpa only [mem_coe, mem_sigma, mem_univ, true_and, mem_filter] using hp)
      (fun v _ => hfs v) (fun _ _ => by simp only [Equiv.symm_apply_apply])).symm
  · simp only [monomial, block]
    rw [← prod_sigma (f := fun p : (_ : Fin k) × Fin ℓ =>
      bitVal F (x (finProdFinEquiv (p.1, p.2))))]
    exact prod_nbij' (fun v => Sigma.mk (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2)
      (fun p => finProdFinEquiv (p.1, p.2))
      (fun v hv => by simpa only [mem_sigma, mem_univ, true_and, mem_filter, hfs] using hv)
      (fun p hp => by simpa only [mem_sigma, mem_univ, true_and, mem_filter] using hp)
      (fun v _ => hfs v) (fun _ _ => by simp only [Equiv.symm_apply_apply])
      (fun v _ => by rw [hfs])

/-- **Multi-block multiplication dichotomy**: for any `Q ∈ lowDegree F (Fin (k * (2 * m + 1))) d`
and any generator `a` with `∀ i, #(a i).1 ≤ m` satisfying `FirstFlagUnset (isLowBlock m d)`,
`Q * genMul a` lies in the span of generators `b` that EITHER satisfy
`FirstFlagUnset (isLowBlock m d)` OR have strictly smaller total weight
`totalWt m d b < totalWt m d a`. -/
private theorem mul_genMul_mem_allowed_or_lt (h2 : (2 : F) ≠ 0)
    {Q : BitString (k * (2 * m + 1)) → F}
    (hQ : Q ∈ lowDegree F (Fin (k * (2 * m + 1))) d)
    {a : Fin k → Finset (Fin (2 * m + 1)) × Bool}
    (hall : FirstFlagUnset (isLowBlock m d) a) :
    Q * genMul a ∈
      Submodule.span F (genMul '' {b : Fin k → Finset (Fin (2 * m + 1)) × Bool |
        (∀ i, #(b i).1 ≤ m) ∧
        (FirstFlagUnset (isLowBlock m d) b ∨ totalWt m d b < totalWt m d a)}) := by
  let V := Submodule.span F ((genMul (F := F)) '' {b : Fin k → Finset (Fin (2 * m + 1)) × Bool |
    (∀ i, #(b i).1 ≤ m) ∧
    (FirstFlagUnset (isLowBlock m d) b ∨ totalWt m d b < totalWt m d a)})
  suffices hle : lowDegree F (Fin (k * (2 * m + 1))) d ≤ V.comap (LinearMap.mulRight F (genMul a))
    from hle hQ
  refine Submodule.span_le.2 ?_
  rintro _ ⟨S, hS, rfl⟩
  let T : Fin k → Finset (Fin (2 * m + 1)) := fun i =>
    univ.filter fun j => finProdFinEquiv (i, j) ∈ S
  obtain ⟨hT_sum, hmon_blk⟩ := blockSlice_card_and_monomial (F := F) S
  have hT_le : ∀ i : Fin k, #(T i) ≤ d := fun i =>
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (hT_sum.le.trans hS)
  let P_blk : Fin k → Set (Finset (Fin (2 * m + 1)) × Bool) := fun i =>
    {c' | #c'.1 ≤ m ∧
      ((isLowBlock m d c'.1 = isLowBlock m d (a i).1 ∧
          (isLowBlock m d (a i).1 → c'.2 = (a i).2) ∧
          blockWt m d c'.1 ≤ blockWt m d (a i).1 + 2 * #(T i)) ∨
        blockWt m d c'.1 + (2 * d + 1) ≤ blockWt m d (a i).1 + 2 * #(T i))}
  have hprod_mem := prod_mem_span_of_forall_mem_span (F := F) (k := k) (m := m)
    (fun _ => atomMul) P_blk (f := fun i => monomial F (T i) * atomMul (a i))
    (fun i => monomial_mul_atomMul_mem h2 (a i) (hT_le i))
  have hsub : Submodule.span F
      ((fun b : Fin k → Finset (Fin (2 * m + 1)) × Bool =>
          fun x : BitString (k * (2 * m + 1)) => ∏ i : Fin k, atomMul (b i) (block x i)) ''
        {b | ∀ i, b i ∈ P_blk i}) ≤ V := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, hb, rfl⟩
    refine Submodule.subset_span ⟨b, ⟨fun i => (hb i).1, ?_⟩, rfl⟩
    by_cases hdrop : ∃ i₀ : Fin k,
        blockWt m d (b i₀).1 + (2 * d + 1) ≤ blockWt m d (a i₀).1 + 2 * #(T i₀)
    · right
      obtain ⟨i₀, hi₀⟩ := hdrop
      have hother : ∀ i : Fin k, blockWt m d (b i).1 ≤ blockWt m d (a i).1 + 2 * #(T i) := fun i =>
        (hb i).2.elim (fun h => h.2.2) (fun h => by omega)
      have hsum_erase : ∑ i ∈ univ.erase i₀, blockWt m d (b i).1 ≤
          ∑ i ∈ univ.erase i₀, (blockWt m d (a i).1 + 2 * #(T i)) :=
        sum_le_sum fun i _ => hother i
      have h1 : totalWt m d b + (2 * d + 1) ≤
          ∑ i : Fin k, (blockWt m d (a i).1 + 2 * #(T i)) := by
        unfold totalWt
        rw [← add_sum_erase univ (fun i => blockWt m d (b i).1) (mem_univ i₀),
          ← add_sum_erase univ (fun i => blockWt m d (a i).1 + 2 * #(T i)) (mem_univ i₀)]
        omega
      rw [sum_add_distrib, ← mul_sum, hT_sum] at h1
      have hS' : #S ≤ d := hS
      change totalWt m d b + (2 * d + 1) ≤ totalWt m d a + 2 * #S at h1
      omega
    · left
      push Not at hdrop
      have hkeep : ∀ i : Fin k,
          isLowBlock m d (b i).1 = isLowBlock m d (a i).1 ∧
          (isLowBlock m d (a i).1 → (b i).2 = (a i).2) := fun i =>
        (hb i).2.elim (fun h => ⟨h.1, h.2.1⟩) (fun hbad => absurd hbad (not_le.mpr (hdrop i)))
      intro i hi hmi
      have hia : isLowBlock m d (a i).1 := (hkeep i).1 ▸ hi
      rw [(hkeep i).2 hia]
      exact hall i hia fun j hj => (hkeep j).1 ▸ hmi j hj
  change (monomial F S * genMul a) ∈ V
  rw [show (monomial F S * genMul (F := F) a) =
      fun x => ∏ i : Fin k, (monomial F (T i) * atomMul (F := F) (a i)) (block x i) from
    funext fun x => by simp only [Pi.mul_apply, genMul, hmon_blk x, ← prod_mul_distrib, T]]
  exact hsub hprod_mem

/-- Sign-product identity for `xorMajority`: `1 - 2 * bitVal F (xorMajority k (2 * m + 1) x)`
equals `∏ i, sMaj (block x i)`. -/
private theorem one_sub_two_bitVal_xorMajority (x : BitString (k * (2 * m + 1))) :
    (1 - 2 * bitVal F (xorMajority k (2 * m + 1) x)) = ∏ i : Fin k, sMaj (block x i) := by
  suffices ∀ s : Finset (Fin k),
      (1 - 2 * bitVal F (parityOn s fun i => majority (2 * m + 1) (block x i))) =
        ∏ i ∈ s, sMaj (block x i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [bitVal]
  | insert i s hi ih =>
    rw [parityOn_insert hi, prod_insert hi, ← ih]
    unfold sMaj
    cases majority (2 * m + 1) (block x i) <;>
      cases parityOn s (fun j => majority (2 * m + 1) (block x j)) <;>
      simp [bitVal] <;> ring

/-- Every `genMul a` agrees on the agreement set `E` with a linear combination of allowed
generators satisfying `FirstFlagUnset (isLowBlock m d)`. -/
private theorem genMul_mem_agreeSubmodule [DecidableEq F] (h2 : (2 : F) ≠ 0)
    {P : BitString (k * (2 * m + 1)) → F} (hP : P ∈ lowDegree F (Fin (k * (2 * m + 1))) d) :
    let E : Finset (BitString (k * (2 * m + 1))) :=
      {x | P x = bitVal F (xorMajority k (2 * m + 1) x)}
    let V := Submodule.span F ((genMul (F := F)) '' {a : Fin k → Finset (Fin (2 * m + 1)) × Bool |
      (∀ i, #(a i).1 ≤ m) ∧ FirstFlagUnset (isLowBlock m d) a})
    ∀ a : Fin k → Finset (Fin (2 * m + 1)) × Bool,
      (∀ i, #(a i).1 ≤ m) → genMul a ∈ agreeSubmodule E V := by
  intro E V
  let Q : BitString (k * (2 * m + 1)) → F := (1 : BitString _ → F) - (2 : F) • P
  have hQ : Q ∈ lowDegree F (Fin (k * (2 * m + 1))) d :=
    sub_mem (one_mem_lowDegree d) (Submodule.smul_mem _ _ hP)
  suffices hgen : ∀ w : ℕ, ∀ a : Fin k → Finset (Fin (2 * m + 1)) × Bool,
      (∀ i, #(a i).1 ≤ m) → totalWt m d a = w → genMul a ∈ agreeSubmodule E V from
    fun a ha => hgen (totalWt m d a) a ha rfl
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro a ha hwa
    by_cases hall : FirstFlagUnset (isLowBlock m d) a
    · exact ⟨genMul a, Submodule.subset_span ⟨a, ⟨ha, hall⟩, rfl⟩, fun _ _ => rfl⟩
    simp only [FirstFlagUnset, not_forall, Bool.not_eq_false] at hall
    obtain ⟨i, hi, hmi, hb⟩ := hall
    let a' : Fin k → Finset (Fin (2 * m + 1)) × Bool := fun j => ((a j).1, !(a j).2)
    have hall' : FirstFlagUnset (isLowBlock m d) a' :=
      (firstFlagUnset_iff (g := isLowBlock m d) (a := a') (i := i) hi hmi).2 (by simp [a', hb])
    have hsubU : Submodule.span F (genMul '' {b : Fin k → Finset (Fin (2 * m + 1)) × Bool |
        (∀ j, #(b j).1 ≤ m) ∧
        (FirstFlagUnset (isLowBlock m d) b ∨ totalWt m d b < totalWt m d a')}) ≤
        agreeSubmodule E V := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨b, ⟨hb_le, hcase⟩, rfl⟩
      rcases hcase with hok | hlt
      · exact ⟨genMul b, Submodule.subset_span ⟨b, ⟨hb_le, hok⟩, rfl⟩, fun _ _ => rfl⟩
      · exact ih (totalWt m d b) (by change totalWt m d b < totalWt m d a at hlt; omega) b hb_le rfl
    obtain ⟨g, hg, hgx⟩ := hsubU (mul_genMul_mem_allowed_or_lt h2 hQ hall')
    refine ⟨g, hg, fun x hx => (hgx x hx).trans ?_⟩
    have hxQ : Q x = ∏ j : Fin k, sMaj (block x j) := by
      simp only [Q, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, (mem_filter.1 hx).2]
      exact one_sub_two_bitVal_xorMajority x
    simp only [Pi.mul_apply, hxQ, genMul, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    simp only [a', atomMul, Pi.mul_apply, ← mul_assoc]
    rcases Bool.eq_false_or_eq_true (a j).2 with hbj | hbj <;> simp [hbj, sMaj_mul_self]

/-- **All-field agreement bound in characteristic `≠ 2` (`(2 : F) ≠ 0`)**:
`2 * #E ≤ 2 ^ (k * (2 * m + 1)) + (2 * #{A | #A ≤ m ∧ m < #A + 2 * d}) ^ k`. -/
private theorem two_mul_card_agree_xorMajority_le_of_two_ne_zero [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {d : ℕ} {P : BitString (k * (2 * m + 1)) → F}
    (hP : P ∈ lowDegree F (Fin (k * (2 * m + 1))) d) :
    2 * #{x | P x = bitVal F (xorMajority k (2 * m + 1) x)} ≤
      2 ^ (k * (2 * m + 1)) +
        (2 * #{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + 2 * d}) ^ k := by
  set S : Finset (Finset (Fin (2 * m + 1))) := {A | #A ≤ m}
  set T := {a ∈ Fintype.piFinset fun _ : Fin k => S ×ˢ (univ : Finset Bool) |
    FirstFlagUnset (isLowBlock m d) a}
  set E := ({x | P x = bitVal F (xorMajority k (2 * m + 1) x)} : Finset _)
  set V := Submodule.span F ((genMul (F := F)) '' {a : Fin k → Finset (Fin (2 * m + 1)) × Bool |
    (∀ i, #(a i).1 ≤ m) ∧ FirstFlagUnset (isLowBlock m d) a})
  have hE : #E ≤ #T :=
      LinearAlgebra.card_le_of_forall_exists_mem_span_eq E T (genMul (F := F)) fun f => by
    have hleU : Submodule.span F (genMul '' {a : Fin k → Finset (Fin (2 * m + 1)) × Bool |
        ∀ i, #(a i).1 ≤ m}) ≤ agreeSubmodule E V := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      exact genMul_mem_agreeSubmodule h2 hP a ha
    have hfun : f = ∑ z : BitString (k * (2 * m + 1)),
        f z • fun x : BitString (k * (2 * m + 1)) =>
          ∏ i : Fin k, (fun y : BitString (2 * m + 1) =>
            if y = block z i then (1 : F) else 0) (block x i) := by
      funext x
      rw [Finset.sum_apply, sum_eq_single x]
      · simp
      · intro z _ hzx
        have hex : ∃ i : Fin k, block x i ≠ block z i := by
          by_contra h
          push Not at h
          apply hzx
          funext v
          obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective v
          exact (congrFun (h i) j).symm
        obtain ⟨i, hi⟩ := hex
        rw [Pi.smul_apply, prod_eq_zero (mem_univ i) (ite_eq_right hi), smul_zero]
      · intro h
        exact absurd (mem_univ x) h
    have hf_U : f ∈ agreeSubmodule E V := by
      rw [hfun]
      refine Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ <| hleU <|
        prod_mem_span_of_forall_mem_span (F := F) (k := k) (m := m)
          (fun _ => atomMul) (fun _ => {c : Finset (Fin (2 * m + 1)) × Bool | #c.1 ≤ m})
          (f := fun i y => if y = block z i then (1 : F) else 0)
          (fun _ => mem_span_atomMul h2 _)
    obtain ⟨g, hg, hgx⟩ := hf_U
    refine ⟨g, ?_, hgx⟩
    convert hg using 3
    ext a
    simp [T, S, Fintype.mem_piFinset]
  simpa only [isLowBlock, not_le] using (Nat.mul_le_mul_left 2 hE).trans
    (two_mul_card_filter_firstFlagUnset_small_le k m (isLowBlock m d))

end CharNeTwoField

/-! ### 3. Unified all-field agreement, correlation, and balancedness theorems -/

/-- **All-field combinatorial agreement bound (`[CHLLTV2026]`):**
over **any** field `F` (of any characteristic), every `P ∈ lowDegree F (Fin (k * (2 * m + 1))) d`
(not necessarily `{0, 1}`-valued) agrees with `bitVal F (xorMajority k (2 * m + 1) ·)` on at most
`(2 ^ (k * (2 * m + 1)) + (2 * N) ^ k) / 2` inputs, where `N = #{A | #A ≤ m ∧ m < #A + 2 * d}`.
In characteristic `2` this delegates directly to `two_mul_card_agree_xorMajority_le` (which retains
the sharper band `m < #A + d`). -/
theorem two_mul_card_agree_xorMajority_le_allField {F : Type*} [Field F] [DecidableEq F]
    {k m d : ℕ} {P : BitString (k * (2 * m + 1)) → F}
    (hP : P ∈ lowDegree F (Fin (k * (2 * m + 1))) d) :
    2 * #{x | P x = bitVal F (xorMajority k (2 * m + 1) x)} ≤
      2 ^ (k * (2 * m + 1)) +
        (2 * #{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + 2 * d}) ^ k := by
  by_cases h2 : (2 : F) = 0
  · have hchar : CharP F 2 := ⟨fun n => by
      rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
      · simp [h2]
      · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add, Nat.cast_one,
          one_ne_zero, false_iff]
        omega⟩
    refine (two_mul_card_agree_xorMajority_le hP).trans ?_
    have hsub : ({A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + d} : Finset _) ⊆
        ({A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + 2 * d} : Finset _) := fun A hA => by
      simp only [mem_filter, mem_univ, true_and] at hA ⊢
      omega
    have hcard := card_le_card hsub
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hcard) k) _
  · exact two_mul_card_agree_xorMajority_le_of_two_ne_zero h2 hP

/-- **All-field analytic agreement bound (`[CHLLTV2026]`):**
over **any** field `F`, for odd `ℓ` and any (not necessarily `{0, 1}`-valued) function
`P ∈ lowDegree F (Fin (k * ℓ)) d`, the fraction of inputs on which `P` equals
`bitVal F (xorMajority k ℓ ·)` is at most `1 / 2 + (1 / 2) * (4 * d / √ℓ) ^ k`. -/
theorem real_agree_xorMajority_le_allField {F : Type*} [Field F] [DecidableEq F]
    {k ℓ d : ℕ} (hℓ : Odd ℓ) {P : BitString (k * ℓ) → F}
    (hP : P ∈ lowDegree F (Fin (k * ℓ)) d) :
    (#{x : BitString (k * ℓ) | P x = bitVal F (xorMajority k ℓ x)} : ℝ) / (2 : ℝ) ^ (k * ℓ) ≤
      1 / 2 + (1 / 2 : ℝ) * (4 * (d : ℝ) / Real.sqrt ℓ) ^ k := by
  obtain ⟨m, rfl⟩ := hℓ
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k * (2 * m + 1)) := by positivity
  have hnat : 2 * (#{x : BitString (k * (2 * m + 1)) |
        P x = bitVal F (xorMajority k (2 * m + 1) x)} : ℝ) ≤
      (2 : ℝ) ^ (k * (2 * m + 1)) +
        (2 * (#{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + 2 * d} : ℝ)) ^ k := by
    exact_mod_cast two_mul_card_agree_xorMajority_le_allField hP
  have hband : 2 * (#{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + 2 * d} : ℝ) /
      (2 : ℝ) ^ (2 * m + 1) ≤ 4 * (d : ℝ) / Real.sqrt (2 * m + 1 : ℕ) := by
    have hN : (#{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + 2 * d} : ℝ) ≤
        2 * (d : ℝ) * ((2 * m + 1).choose m : ℝ) := by
      have := card_filter_card_le_le_choose m (2 * d)
      exact_mod_cast this
    have hC := choose_mul_sqrt_le m
    have hs : 0 < Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    rw [div_le_div_iff₀ (by positivity) hs]
    calc 2 * (#{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + 2 * d} : ℝ) *
            Real.sqrt ((2 * m + 1 : ℕ) : ℝ)
        ≤ 2 * (2 * (d : ℝ) * ((2 * m + 1).choose m : ℝ)) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
          gcongr
      _ = 4 * (d : ℝ) * (((2 * m + 1).choose m : ℝ) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) := by ring
      _ ≤ 4 * (d : ℝ) * (2 : ℝ) ^ (2 * m + 1) := by gcongr
  have hpow : (2 * (#{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + 2 * d} : ℝ)) ^ k /
      (2 : ℝ) ^ (k * (2 * m + 1)) ≤ (4 * (d : ℝ) / Real.sqrt (2 * m + 1 : ℕ)) ^ k := by
    rw [mul_comm k (2 * m + 1), pow_mul, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) hband k
  rw [div_le_iff₀ h2pos]
  have hpow' : (2 * (#{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + 2 * d} : ℝ)) ^ k ≤
      (4 * (d : ℝ) / Real.sqrt (2 * m + 1 : ℕ)) ^ k * (2 : ℝ) ^ (k * (2 * m + 1)) :=
    (div_le_iff₀ h2pos).1 hpow
  linarith

/-- **Exponential correlation bound for polynomials over arbitrary fields (`[CHLLTV2026]`):**
for every field `F`, odd `ℓ`, and Boolean function `p : BooleanFunction (k * ℓ)` whose
`{0, 1}`-embedding into `F` has degree at most `d`,
`|𝔼 x, signVal (xorMajority k ℓ x) * signVal (p x)| ≤ (4 * d / √ℓ) ^ k`. -/
theorem abs_expect_signVal_xorMajority_mul_signVal_le_allField {F : Type*} [Field F]
    {k ℓ d : ℕ} (hℓ : Odd ℓ) {p : BooleanFunction (k * ℓ)}
    (hp : (fun x => bitVal F (p x)) ∈ lowDegree F (Fin (k * ℓ)) d) :
    |𝔼 x, signVal (xorMajority k ℓ x) * signVal (p x)| ≤
      (4 * (d : ℝ) / Real.sqrt ℓ) ^ k := by
  classical
  have hinj (a b : Bool) : bitVal F a = bitVal F b ↔ a = b := by
    cases a <;> cases b <;> simp [bitVal]
  have h₁ := real_agree_xorMajority_le_allField hℓ hp
  have hnot_eq : (fun x => bitVal F (!p x)) = 1 - fun x => bitVal F (p x) :=
    funext fun x => by simp [bitVal_not]
  have h₂ := real_agree_xorMajority_le_allField hℓ (hnot_eq ▸ one_sub_mem_lowDegree hp)
  simp only [hinj] at h₁ h₂
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k * ℓ) := by positivity
  have h₁' : 2 * (#{x : BitString (k * ℓ) | p x = xorMajority k ℓ x} : ℝ) ≤
      (2 : ℝ) ^ (k * ℓ) + (4 * (d : ℝ) / Real.sqrt ℓ) ^ k * (2 : ℝ) ^ (k * ℓ) := by
    rw [div_le_iff₀ h2pos] at h₁
    linarith
  have h₂' : 2 * (#{x : BitString (k * ℓ) | (!p x) = xorMajority k ℓ x} : ℝ) ≤
      (2 : ℝ) ^ (k * ℓ) + (4 * (d : ℝ) / Real.sqrt ℓ) ^ k * (2 : ℝ) ^ (k * ℓ) := by
    rw [div_le_iff₀ h2pos] at h₂
    linarith
  have hres := abs_expect_signVal_mul_le_of_two_mul_card_le h₁' h₂'
  rwa [mul_div_cancel_right₀ _ h2pos.ne'] at hres

/-- **`MvPolynomial` all-field correlation bound (`[CHLLTV2026]`):**
for odd `ℓ`, every multivariate polynomial `P : MvPolynomial (Fin (k * ℓ)) F` of total degree at
most `d` computing a Boolean function `p` on `{0, 1}^{k * ℓ}` over any field `F` has `±1`
correlation at most `(4 * d / √ℓ) ^ k` with `xorMajority k ℓ`. The bound can fail for even `ℓ`,
where ties unbalance `majority`: at `k = 1`, `ℓ = 2`, `d = 0` it is `0`, but a constant has
correlation `1 / 2` in absolute value. -/
theorem abs_expect_signVal_xorMajority_mul_mvPolynomial_le {F : Type*} [Field F]
    {k ℓ d : ℕ} (hℓ : Odd ℓ) (P : MvPolynomial (Fin (k * ℓ)) F)
    (hdeg : P.totalDegree ≤ d) {p : BooleanFunction (k * ℓ)}
    (hp : ∀ x : BitString (k * ℓ), MvPolynomial.eval (fun i => bitVal F (x i)) P = bitVal F (p x)) :
    |𝔼 x, signVal (xorMajority k ℓ x) * signVal (p x)| ≤
      (4 * (d : ℝ) / Real.sqrt ℓ) ^ k := by
  have hmem : (fun x => bitVal F (p x)) ∈ lowDegree F (Fin (k * ℓ)) d := by
    rw [lowDegree_eq_map_restrictTotalDegree]
    refine ⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 hdeg, funext fun x => ?_⟩
    rw [← hp x]
    exact evalCubeHom_apply P x
  exact abs_expect_signVal_xorMajority_mul_signVal_le_allField hℓ hmem

/-- **Balancedness of `xorMajority`**: for `k ≥ 1` and odd `ℓ = 2 * m + 1`, `xorMajority k ℓ`
takes each Boolean value on exactly half of `{0, 1} ^ (k * ℓ)`. -/
theorem card_filter_xorMajority_eq {k m : ℕ} (hk : 1 ≤ k) (b : Bool) :
    2 * #{x : BitString (k * (2 * m + 1)) | xorMajority k (2 * m + 1) x = b} =
      2 ^ (k * (2 * m + 1)) := by
  let i₀ : Fin k := ⟨0, hk⟩
  let flipBlock0 : BitString (k * (2 * m + 1)) → BitString (k * (2 * m + 1)) := fun x v =>
    if (finProdFinEquiv.symm v).1 = i₀ then !(x v) else x v
  have hinv : ∀ x, flipBlock0 (flipBlock0 x) = x := fun x => by
    funext v
    simp only [flipBlock0]
    split_ifs <;> simp
  have hblk0 : ∀ x, block (flipBlock0 x) i₀ = fun j => !(block x i₀ j) := fun x => by
    funext j
    simp only [block, flipBlock0, Equiv.symm_apply_apply, ↓reduceIte]
  have hblk_ne : ∀ x (i : Fin k), i ≠ i₀ → block (flipBlock0 x) i = block x i := fun x i hi => by
    funext j
    simp only [block, flipBlock0, Equiv.symm_apply_apply, hi, ↓reduceIte]
  have hflip_xor : ∀ x, xorMajority k (2 * m + 1) (flipBlock0 x) = !(xorMajority k (2 * m + 1) x) :=
    fun x => by
      simp only [xorMajority, parity]
      rw [parityOn_eq_xor_erase (mem_univ i₀), parityOn_eq_xor_erase (mem_univ i₀), hblk0,
        majority_not]
      have hrest :
          parityOn (univ.erase i₀) (fun i => majority (2 * m + 1) (block (flipBlock0 x) i)) =
          parityOn (univ.erase i₀) (fun i => majority (2 * m + 1) (block x i)) :=
        parityOn_congr fun i hi => by rw [hblk_ne x i (ne_of_mem_erase hi)]
      rw [hrest]
      cases majority (2 * m + 1) (block x i₀) <;>
        cases parityOn (univ.erase i₀) (fun i => majority (2 * m + 1) (block x i)) <;> rfl
  have hcard_not : #{x : BitString (k * (2 * m + 1)) | xorMajority k (2 * m + 1) x = !b} =
      #{x : BitString (k * (2 * m + 1)) | xorMajority k (2 * m + 1) x = b} :=
    card_nbij' flipBlock0 flipBlock0
      (fun x hx => by
        simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hx ⊢
        rw [hflip_xor, hx, Bool.not_not])
      (fun x hx => by
        simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hx ⊢
        rw [hflip_xor, hx])
      (fun x _ => hinv x) (fun x _ => hinv x)
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (BitString (k * (2 * m + 1)))))
    (fun x => xorMajority k (2 * m + 1) x = b)
  have hfilt : (univ.filter fun x : BitString (k * (2 * m + 1)) =>
      ¬xorMajority k (2 * m + 1) x = b) =
      univ.filter fun x : BitString (k * (2 * m + 1)) => xorMajority k (2 * m + 1) x = !b := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    cases xorMajority k (2 * m + 1) x <;> cases b <;> simp
  rw [hfilt, hcard_not, card_univ, BitString.card] at hsum
  omega

end Cslib.BitString
