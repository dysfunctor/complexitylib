/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Spectra with substantial weight outside a small family

The inner product has a flat spectrum. A random Boolean function has substantial weight
at high degrees with probability at least one half, by pairing it with its product with
the full parity. In even dimensions this pairing counts the middle level as high.

## Main results

* `Cslib.BitString.half_lt_sum_fourierCoeff_sq_innerProduct` treats arbitrary small families.
* `Cslib.BitString.card_le_two_mul_card_large_fourier_tail` gives a random-function bound.
* `Cslib.BitString.card_large_fourier_tail_two` shows why the cutoff matters.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 3.35, p. 89.
-/

public section

namespace Cslib.BitString

open Finset

/-- On `2n` bits, no family of fewer than half the frequencies captures half the Fourier
weight of the inner product [O'Donnell, Exercise 3.35(a)][ODonnell2014]. -/
theorem half_lt_sum_fourierCoeff_sq_innerProduct {n : ℕ} (F : Finset (Finset (Fin (n + n))))
    (hF : 2 * #F < 2 ^ (n + n)) :
    1 / 2 < ∑ S ∈ Fᶜ,
      fourierCoeff (fun z : BitString (n + n) => signVal (fstBits z ⬝ᵥ sndBits z)) S ^ 2 := by
  simp_rw [← sq_abs (fourierCoeff _ _), abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits]
  rw [sum_const, nsmul_eq_mul, div_pow, one_pow, ← pow_mul, mul_two, mul_one_div,
    div_lt_div_iff₀ (by norm_num) (by positivity), one_mul]
  have h := card_add_card_compl F
  rw [Fintype.card_finset, Fintype.card_fin] at h
  exact_mod_cast (show 2 ^ (n + n) < #Fᶜ * 2 by omega)

/-- **High-degree weight of a random Boolean function.** For `2t < n`, at least half the
functions have weight greater than `1/4` above degree `t`. This gives [O'Donnell,
Exercise 3.35(b)][ODonnell2014] for odd `n` and corrects its cutoff to include the middle
level for even `n`. See `card_large_fourier_tail_two` for the obstruction. -/
theorem card_le_two_mul_card_large_fourier_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (ht : 2 * t < Fintype.card ι) :
    Fintype.card ((ι → Bool) → Bool) ≤ 2 * #{f : (ι → Bool) → Bool |
      1 / 4 < ∑ S with t < #S, fourierCoeff (fun x => signVal (f x)) S ^ 2} := by
  let W (f : (ι → Bool) → Bool) (S : Finset ι) := fourierCoeff (fun x => signVal (f x)) S ^ 2
  let A : Finset (Finset ι) := {S : Finset ι | t < #S}
  let B : Finset ((ι → Bool) → Bool) := {f : (ι → Bool) → Bool | 1 / 4 < ∑ S ∈ A, W f S}
  let flip (f : (ι → Bool) → Bool) := fun x => parityOn univ x ^^ f x
  have hinv : Function.Involutive flip := fun f => funext fun x => by simp [flip]
  have hw (f : (ι → Bool) → Bool) (S : Finset ι) : W (flip f) Sᶜ = W f S := by
    have hc : symmDiff univ Sᶜ = S := by ext; simp [Finset.mem_symmDiff]
    have he : (fun x => signVal (flip f x)) = fun x => chi ℝ univ x * signVal (f x) :=
      funext fun x => by rw [chi_eq_signVal_parityOn, ← signVal_xor]
    simp only [W, he, fourierCoeff_chi_mul, hc]
  have hcard : #Bᶜ ≤ #B := by
    refine card_le_card_of_injOn flip ?_ hinv.injective.injOn
    intro f hf
    have hf' : ∑ S ∈ A, W f S ≤ 1 / 4 := not_lt.mp fun h =>
      (mem_compl.mp hf) (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hle : ∑ S ∈ Aᶜ, W f S ≤ ∑ S ∈ A, W (flip f) S := by
      have hsub : Aᶜ.image compl ⊆ A := by
        intro T hT
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
        simp only [A, mem_compl, mem_filter, mem_univ, true_and, not_lt, card_compl] at hS ⊢
        omega
      refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub
        (f := W (flip f)) (fun _ _ _ => sq_nonneg _))
      rw [sum_image compl_injective.injOn]
      exact sum_congr rfl fun S _ => (hw f S).symm
    have hone : ∑ S ∈ A, W f S + ∑ S ∈ Aᶜ, W f S = 1 := by
      rw [sum_add_sum_compl]
      exact sum_fourierCoeff_sq_signVal f
    exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
  change _ ≤ 2 * #B
  have := card_add_card_compl B
  omega

/-- On two bits only parity and its negation have more than a quarter of their weight
above degree one. This gives probability `2/16`, contradicting the uniform lower bound
`1/2` in [O'Donnell, Exercise 3.35(b)][ODonnell2014] at its stated cutoff. -/
theorem card_large_fourier_tail_two :
    #{f : (Fin 2 → Bool) → Bool |
      1 / 4 < ∑ S with 1 < #S, fourierCoeff (fun x => signVal (f x)) S ^ 2} = 2 := by
  let p := parityOn (univ : Finset (Fin 2))
  let c (f : (Fin 2 → Bool) → Bool) := fourierCoeff (fun x => signVal (f x)) univ
  have hc (f : (Fin 2 → Bool) → Bool) : 1 / 2 < c f ↔ f = p := by
    rw [show c f = _ from fourierCoeff_signVal f univ, Fintype.card_fin]
    change 1 / 2 < 1 - 2 * (hammingDist f p : ℝ) / 2 ^ 2 ↔ _
    constructor
    · intro h
      by_contra hne
      have hd : (1 : ℝ) ≤ hammingDist f p := by
        exact_mod_cast Nat.succ_le_of_lt (hammingDist_pos.mpr hne)
      linarith
    · rintro rfl
      norm_num
  have hm : (univ.filter fun S : Finset (Fin 2) => 1 < #S) =
      ({univ} : Finset (Finset (Fin 2))) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_singleton, ← card_eq_iff_eq_univ,
      Fintype.card_fin]
    have := S.card_le_univ.trans_eq (Fintype.card_fin _)
    omega
  simp only [hm, sum_singleton]
  have hp : p ≠ (fun x => !(p x)) := fun h => by
    have hh := congrFun h 0
    exact Bool.not_ne_self _ hh.symm
  refine Eq.trans ?_ (card_pair hp)
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  have hn : c (fun x => !(f x)) = -c f := by
    simp only [c, fourierCoeff, signVal_not, neg_mul, expect_neg_distrib]
  have he : (fun x => !(f x)) = p ↔ f = (fun x => !(p x)) := by
    simp only [funext_iff]
    exact forall_congr' fun x => by cases f x <;> cases p x <;> decide
  rw [← he, ← hc, ← hc, hn]
  change 1 / 4 < c f ^ 2 ↔ _
  constructor
  · intro h
    by_contra! hle
    nlinarith [hle.1, hle.2]
  · rintro (h | h) <;> nlinarith

end Cslib.BitString
