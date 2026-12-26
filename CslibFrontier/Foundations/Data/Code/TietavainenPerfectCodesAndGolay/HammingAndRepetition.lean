/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic

import CslibFrontier.Foundations.Data.Code.ProjectiveHamming
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Hamming Codes, Binary Repetition Codes, and Radius-1 Classification

This module develops the constructive families and radius-`1` classification needed for the
Tietäväinen–van Lint–Zinoviev–Leontiev prime-power perfect-code classification:

* Alphabet transport for `IsPerfectCode` (`isPerfectCode_equiv_alphabet`),
* Binary odd-length repetition codes (`exists_binaryRepetition_perfect`),
* General `q`-ary projective Hamming `1`-perfect codes over `GaloisField p f`
  (`exists_hamming_perfect`),
* Trivial (`#C = 1`) vs. nontrivial (`#C ≥ 2`) threshold lemmas,
* Prime-power sphere-packing volume factorization (`sphereVol_eq_prime_pow_of_isPerfectCode`),
* Complete `e = 1` prime-power classification (`primePow_e_eq_one_classification`).

## Main definitions

* `Cslib.Code.TietavainenGolay.sphereVol`: closed Hamming ball volume
  `∑ j ≤ e, C(n, j) * (q - 1)^j`.

## Main results

* `Cslib.Code.TietavainenGolay.exists_binaryRepetition_perfect`: existence of an `e`-perfect
  binary repetition code of length `2e + 1` and cardinality `2`.
* `Cslib.Code.TietavainenGolay.exists_hamming_perfect`: existence of a `1`-perfect `q`-ary
  Hamming code of length `(q^r - 1) / (q - 1)` over any prime-power alphabet `|α| = p^f`.
* `Cslib.Code.TietavainenGolay.primePow_e_eq_one_classification`: every `1`-perfect code of
  length `n ≥ 2` over a prime-power alphabet has `q`-ary Hamming parameters.

## Implementation notes

* The projective Hamming parity-check construction is factored through normalized projective
  columns (`SimplexPoint`), whose cardinality identity (`card_simplexPoint_mul`) and pairwise
  linear independence (`hammingParityCheck_minWeight_ge_three`) give a direct proof of minimum
  weight `≥ 3` and `1`-perfection.
-/

assert_not_exists Real

public section

namespace Cslib.Code.TietavainenGolay

open Finset

universe u

/-! ### Sphere Volume, Alphabet Transport, and Binary Repetition Codes -/

/-- Closed Hamming ball volume `∑ j ∈ range (e + 1), C(n, j) * (q - 1)^j`. -/
@[expose] def sphereVol (q n e : ℕ) : ℕ :=
  ∑ j ∈ range (e + 1), n.choose j * (q - 1) ^ j

/-- Transporting an `e`-perfect code along a bijection of alphabets preserves cardinality and
`e`-perfection. -/
lemma isPerfectCode_equiv_alphabet {α : Type u} {β : Type*}
    [DecidableEq α] [DecidableEq β] {n e : ℕ} (eqv : α ≃ β)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    (C.image fun c i => eqv (c i)).card = C.card ∧
      IsPerfectCode e (C.image fun c i => eqv (c i)) := by
  refine ⟨Finset.card_image_of_injective C fun _ _ h =>
    funext fun i => eqv.injective (congr_fun h i), fun z => ?_⟩
  have hdist (x : Fin n → α) :
      codeWordDist z (fun i => eqv (x i)) = codeWordDist (fun i => eqv.symm (z i)) x :=
    congrArg Finset.card (Finset.filter_congr fun _ _ => eqv.symm_apply_eq.not.symm)
  obtain ⟨c, ⟨hcC, hdzc⟩, huniq⟩ := hC fun i => eqv.symm (z i)
  refine ⟨fun i => eqv (c i), ⟨Finset.mem_image_of_mem _ hcC, (hdist c).trans_le hdzc⟩, ?_⟩
  rintro _ ⟨hy, hzy⟩
  obtain ⟨c', hc'C, rfl⟩ := Finset.mem_image.mp hy
  rw [huniq c' ⟨hc'C, (hdist c').symm.trans_le hzy⟩]

/-- Binomial half-sum identity `2 * ∑_{j=0}^e C(2e + 1, j) = 2^(2e + 1)`. -/
lemma binary_half_choose_sum (e : ℕ) :
    2 * ∑ j ∈ range (e + 1), (2 * e + 1).choose j = 2 ^ (2 * e + 1) := by
  have htot := Nat.sum_range_choose (2 * e + 1)
  rw [show 2 * e + 1 + 1 = (e + 1) + (e + 1) by omega, Finset.sum_range_add] at htot
  have hsym : ∑ j ∈ range (e + 1), (2 * e + 1).choose (e + 1 + j) =
      ∑ j ∈ range (e + 1), (2 * e + 1).choose j := by
    rw [← Finset.sum_range_reflect (fun j => (2 * e + 1).choose j) (e + 1)]
    exact Finset.sum_congr rfl fun j hj =>
      Nat.choose_symm_of_eq_add (by grind)
  omega

/-- Existence of an `e`-perfect binary repetition code of length `2e + 1` and size `2`. -/
lemma exists_binaryRepetition_perfect {α : Type u} [Fintype α] [DecidableEq α]
    (hq : Fintype.card α = 2) (e : ℕ) :
    ∃ C : Finset (Fin (2 * e + 1) → α), C.card = 2 ∧ IsPerfectCode e C := by
  let C2 : Finset (Fin (2 * e + 1) → Bool) := {fun _ => false, fun _ => true}
  have hC2card : C2.card = 2 := Finset.card_pair fun h =>
    Bool.false_ne_true (congr_fun h ⟨0, by omega⟩)
  have hC2perf : IsPerfectCode e C2 :=
    isPerfectCode_of_minDist_of_card (fun c₁ hc₁ c₂ hc₂ hcne => by
      simp only [C2, mem_insert, mem_singleton] at hc₁ hc₂
      rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl <;> simp_all [codeWordDist])
      (by simpa [hC2card] using binary_half_choose_sum e)
  obtain ⟨hcard, hperf⟩ := isPerfectCode_equiv_alphabet
    (Fintype.equivOfCardEq (show Fintype.card Bool = Fintype.card α by simp [hq])) hC2perf
  exact ⟨_, hcard.trans hC2card, hperf⟩

/-! ### Projective `q`-ary Hamming Codes -/

section ProjectiveHamming

/-- Distinct normalized projective columns are pairwise linearly independent, so every nonzero
vector in the parity-check kernel has Hamming weight at least `3`. -/
private lemma hammingParityCheck_minWeight_ge_three {F : Type*} [Field F]
    [DecidableEq F] {n r : ℕ} (eCol : Fin n ≃ SimplexPoint F r)
    {c : Fin n → F} (hHc : ∀ i : Fin r, ∑ j : Fin n, c j * (eCol j).val i = 0)
    (hne : c ≠ 0) :
    3 ≤ codeWordWeight c := by
  unfold codeWordWeight
  set S := univ.filter fun j : Fin n => c j ≠ 0
  have hsum : ∑ j ∈ S, c j • (eCol j).val = 0 := by
    ext i
    rw [Finset.sum_apply, Finset.sum_subset (subset_univ S) fun j _ hj =>
      by simp [show c j = 0 by simpa [S] using hj]]
    simpa [smul_eq_mul] using hHc i
  have hpos : 0 < S.card := Nat.pos_of_ne_zero (mt codeWordWeight_eq_zero.mp hne)
  by_contra hlt
  rcases (by omega : S.card = 1 ∨ S.card = 2) with hw1 | hw2
  · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hw1
    have hcj0 : c j₀ ≠ 0 := by simpa [S] using (hj₀ ▸ mem_singleton_self j₀ : j₀ ∈ S)
    rw [hj₀, Finset.sum_singleton] at hsum
    obtain ⟨k, hvk, _⟩ := (eCol j₀).property
    exact hcj0 (by simpa [hvk] using congr_fun hsum k)
  · obtain ⟨j₁, j₂, hjne, hj12⟩ := Finset.card_eq_two.mp hw2
    have hcj1 : c j₁ ≠ 0 := by simpa [S] using (hj12 ▸ mem_insert_self j₁ {j₂} : j₁ ∈ S)
    have hcj2 : c j₂ ≠ 0 := by
      simpa [S] using (hj12 ▸ mem_insert_of_mem (mem_singleton_self j₂) : j₂ ∈ S)
    rw [hj12, Finset.sum_pair hjne] at hsum
    have heq : c j₁ • (eCol j₁).val = (-c j₂) • (eCol j₂).val := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hsum
    have hp := (simplexPointProdUnitsEquivNeZero F r).injective
      (show simplexPointProdUnitsEquivNeZero F r
          (eCol j₁, Units.mk0 (c j₁) hcj1) =
        simplexPointProdUnitsEquivNeZero F r
          (eCol j₂, Units.mk0 (-c j₂) (neg_ne_zero.mpr hcj2)) from Subtype.ext heq)
    exact hjne (eCol.injective (congrArg Prod.fst hp))

/-- Existence of a `1`-perfect `q`-ary Hamming code of length `(q^r - 1) / (q - 1)` over any
prime-power alphabet `|α| = p^f`. -/
lemma exists_hamming_perfect {α : Type u} [Fintype α] [DecidableEq α]
    {p f r : ℕ} (hp : Nat.Prime p) (hf : 1 ≤ f) (hq : Fintype.card α = p ^ f) :
    ∃ C : Finset (Fin ((p ^ (f * r) - 1) / (p ^ f - 1)) → α),
      C.card = (p ^ f) ^ ((p ^ (f * r) - 1) / (p ^ f - 1) - r) ∧
      IsPerfectCode 1 C := by
  classical
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let : Fintype (GaloisField p f) := Fintype.ofFinite (GaloisField p f)
  have hFcard : Fintype.card (GaloisField p f) = p ^ f :=
    (Nat.card_eq_fintype_card (α := GaloisField p f)).symm.trans (GaloisField.card p f (by omega))
  have hq_ge2 : 2 ≤ p ^ f := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  -- Index the `n = (q^r - 1) / (q - 1)` normalized projective columns of `GF(p^f)^r`.
  let cols := SimplexPoint (GaloisField p f) r
  have hcols_mul : Fintype.card cols * (p ^ f - 1) = p ^ (f * r) - 1 := by
    simpa only [cols, hFcard, ← pow_mul] using card_simplexPoint_mul (GaloisField p f) r
  set n := (p ^ (f * r) - 1) / (p ^ f - 1)
  have hcols_card : Fintype.card cols = n := by
    dsimp only [n]
    rw [← hcols_mul, Nat.mul_div_cancel _ (by omega)]
  -- Build the surjective parity-check map `H` and verify its kernel is `1`-perfect.
  let eCol : Fin n ≃ cols := (Fintype.equivFinOfCardEq hcols_card).symm
  let H : (Fin n → GaloisField p f) →ₗ[GaloisField p f] (Fin r → GaloisField p f) :=
    (projectiveCheckMatrix eCol).mulVecLin
  have hH_single (j : Fin n) : H (Pi.single j 1) = (eCol j).val := by
    funext i
    simp [H, projectiveCheckMatrix, Matrix.mulVec, dotProduct_single]
  have hH_surj : Function.Surjective H := fun y => by
    let basis (s : Fin r) : cols :=
      ⟨Pi.single s 1, s, Pi.single_eq_same s 1, fun j hj => Pi.single_eq_of_ne hj.ne _⟩
    refine ⟨∑ s : Fin r, y s • Pi.single (eCol.symm (basis s)) 1, ?_⟩
    ext i
    simp [map_sum, hH_single, basis, Pi.single_apply]
  let C := LinearMap.ker H
  have hrank : r + Module.finrank (GaloisField p f) C = n := by
    have hs := LinearMap.finrank_range_add_finrank_ker H
    rw [LinearMap.range_eq_top.mpr hH_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hs
    exact hs
  have hCcard : (univ.filter (· ∈ C)).card = (p ^ f) ^ (n - r) := by
    rw [card_finset_of_submodule, hFcard, show Module.finrank (GaloisField p f) C = n - r by omega]
  have hperfF : IsPerfectCode 1 (univ.filter (· ∈ C)) := by
    refine isPerfectCode_of_minDist_of_card (fun c₁ hc₁ c₂ hc₂ hne => ?_) ?_
    · rw [codeWordDist_sub]
      exact hammingParityCheck_minWeight_ge_three eCol
        (fun i => by
          have hh := congr_fun
            (LinearMap.mem_ker.mp (C.sub_mem (mem_filter.mp hc₁).2 (mem_filter.mp hc₂).2)) i
          simpa only [H, projectiveCheckMatrix, Matrix.mulVecLin_apply, Matrix.mulVec,
            dotProduct_comm, dotProduct, Matrix.of_apply, Pi.zero_apply, mul_comm] using hh)
        (sub_ne_zero.mpr hne)
    · rw [hCcard, hFcard]
      have hvol : ∑ j ∈ range 2, n.choose j * (p ^ f - 1) ^ j = p ^ (f * r) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_one_right, pow_one]
        have := Nat.one_le_pow (f * r) p hp.pos
        rw [← hcols_card]
        omega
      rw [hvol, pow_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
  obtain ⟨hcard', hperf'⟩ := isPerfectCode_equiv_alphabet
    (Fintype.equivOfCardEq
      (show Fintype.card (GaloisField p f) = Fintype.card α by rw [hFcard, hq]))
    hperfF
  exact ⟨_, hcard'.trans hCcard, hperf'⟩

end ProjectiveHamming

/-! ### Triviality Thresholds and Radius-1 Prime-Power Classification -/

section RadiusOne

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Any `e`-perfect code with length `n ≤ e` over a nonempty alphabet is trivial (`C.card = 1`). -/
lemma card_eq_one_of_le_of_isPerfectCode {n e : ℕ}
    (hq : 0 < Fintype.card α) (hne : n ≤ e) {C : Finset (Fin n → α)}
    (hC : IsPerfectCode e C) : C.card = 1 := by
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp hq
  obtain ⟨c₀, ⟨hc₀C, _⟩, huniq⟩ := hC fun _ => a₀
  exact Finset.card_eq_one.mpr ⟨c₀, Finset.ext fun c => by
    simpa only [mem_singleton] using
      ⟨fun hc => huniq c ⟨hc, (codeWordDist_le_length _ _).trans hne⟩, fun h => h ▸ hc₀C⟩⟩

/-- Any `e`-perfect code with `e < n` over an alphabet of size `≥ 2` has at least `2` codewords. -/
lemma two_le_card_of_lt_of_isPerfectCode {n e : ℕ}
    (hq : 2 ≤ Fintype.card α) (hlt : e < n) {C : Finset (Fin n → α)}
    (hC : IsPerfectCode e C) : 2 ≤ C.card := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α)
  obtain ⟨c₀, ⟨hc₀C, _⟩, _⟩ := hC fun _ => a
  have hdiff (x : α) : (if x = a then b else a) ≠ x := by
    by_cases h : x = a
    · simp [h, hab.symm]
    · simp [h, Ne.symm]
  let z : Fin n → α := fun i => if i.val < e + 1 then (if c₀ i = a then b else a) else c₀ i
  have hdz : codeWordDist z c₀ = e + 1 := by
    have hfilt : (univ.filter fun i : Fin n => z i ≠ c₀ i) =
        univ.image (Fin.castLE (by omega : e + 1 ≤ n)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image, z]
      refine ⟨fun hi => ?_, fun ⟨j, hj⟩ => by simpa [← hj, j.isLt] using hdiff (c₀ _)⟩
      by_contra h
      have hge : ¬ i.val < e + 1 := fun hlt' => h ⟨⟨i.val, hlt'⟩, rfl⟩
      simp [hge] at hi
    rw [codeWordDist, hfilt, Finset.card_image_of_injective _ (Fin.castLE_injective _)]
    simp
  obtain ⟨c₁, ⟨hc₁C, hdz1⟩, _⟩ := hC z
  have hne : c₁ ≠ c₀ := fun h => by
    rw [h, hdz] at hdz1
    omega
  exact (Finset.card_pair hne.symm).symm.trans_le
    (Finset.card_le_card (Finset.insert_subset hc₀C (Finset.singleton_subset_iff.mpr hc₁C)))

/-- Over a prime-power alphabet `|α| = p^f`, the Hamming ball volume of an `e`-perfect code is a
power of `p`, and `|C|` is the complementary power of `p`. -/
lemma sphereVol_eq_prime_pow_of_isPerfectCode {p f n e : ℕ}
    (hp : Nat.Prime p) (hq : Fintype.card α = p ^ f)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    ∃ s : ℕ, s ≤ n * f ∧ sphereVol (p ^ f) n e = p ^ s ∧ C.card = p ^ (n * f - s) := by
  have hpack : C.card * sphereVol (p ^ f) n e = p ^ (n * f) := by
    simpa [sphereVol, hq, ← pow_mul, mul_comm f n] using card_mul_sphereVol_eq_of_isPerfectCode hC
  obtain ⟨s, hs_le, hs_eq⟩ := (Nat.dvd_prime_pow hp).mp ⟨C.card, by rw [mul_comm, hpack]⟩
  refine ⟨s, hs_le, hs_eq, Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos (n := s)) ?_⟩
  rw [← pow_add, Nat.sub_add_cancel hs_le, ← hs_eq, hpack]

/-- Every `1`-perfect code of length `n ≥ 2` over a prime-power alphabet `|α| = p^f` has `q`-ary
Hamming parameters `n = (p^(f*r) - 1) / (p^f - 1)` for some `r ≥ 2`. -/
lemma primePow_e_eq_one_classification {p f n : ℕ}
    (hp : Nat.Prime p) (hf : 1 ≤ f) (hq : Fintype.card α = p ^ f)
    (hn : 2 ≤ n) {C : Finset (Fin n → α)} (hC : IsPerfectCode 1 C) :
    ∃ r : ℕ, 2 ≤ r ∧ n = (p ^ (f * r) - 1) / (p ^ f - 1) ∧ C.card = (p ^ f) ^ (n - r) := by
  have hq2 : 2 ≤ p ^ f := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  obtain ⟨s, hs_le, hvol, hcard⟩ := sphereVol_eq_prime_pow_of_isPerfectCode hp hq hC
  have hvol1 : 1 + n * (p ^ f - 1) = p ^ s := by
    simpa [sphereVol, Finset.sum_range_succ] using hvol
  -- Show `f ∣ s` via `(p^f - 1) ∣ (p^(s % f) - 1) < p^f - 1`.
  set r := s / f
  set t := s % f
  have hst : f * r + t = s := Nat.div_add_mod s f
  have hdvd_s : p ^ f - 1 ∣ p ^ s - 1 := ⟨n, by
    rw [mul_comm]
    omega⟩
  have hdvd_fr : p ^ f - 1 ∣ p ^ (f * r) - 1 := by
    simpa [pow_mul] using Nat.sub_dvd_pow_sub_pow (p ^ f) 1 r
  have hsplit : p ^ s - 1 = p ^ t * (p ^ (f * r) - 1) + (p ^ t - 1) := by
    have hmul : p ^ t * (p ^ (f * r) - 1) + p ^ t = p ^ s := by
      rw [Nat.mul_sub, mul_one,
        Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.pos)),
        ← pow_add, add_comm, hst]
    have := Nat.one_le_pow t p hp.pos
    omega
  have hdvd_t : p ^ f - 1 ∣ p ^ t - 1 :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_right hdvd_fr _)).mp (hsplit ▸ hdvd_s)
  have hpt0 : p ^ t - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_t (by
    have := Nat.pow_lt_pow_right hp.one_lt (show t < f from Nat.mod_lt s (by omega))
    have := Nat.one_le_pow t p hp.pos
    omega)
  have ht0 : t = 0 := by
    by_contra h
    have : 1 < p ^ t := by simpa using Nat.pow_lt_pow_right hp.one_lt (Nat.pos_of_ne_zero h)
    omega
  have hs_eq : s = f * r := by omega
  rw [hs_eq] at hvol1 hcard
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hle : p ^ (f * r) ≤ p ^ f :=
      Nat.pow_le_pow_right hp.pos (by simpa using Nat.mul_le_mul_left f (by omega : r ≤ 1))
    have hge : 2 * (p ^ f - 1) ≤ n * (p ^ f - 1) := Nat.mul_le_mul_right _ hn
    omega
  refine ⟨r, hr2, ?_, ?_⟩
  · rw [← Nat.mul_div_cancel n (by omega : 0 < p ^ f - 1),
      show n * (p ^ f - 1) = p ^ (f * r) - 1 by omega]
  · rw [hcard, ← pow_mul, mul_comm f (n - r), Nat.sub_mul, mul_comm r f]

end RadiusOne

end Cslib.Code.TietavainenGolay
