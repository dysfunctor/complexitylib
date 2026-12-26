/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fibers
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Neg
import Mathlib.Tactic.Positivity

/-!
# Affine supports and equality in the uncertainty principle

At a point of maximum absolute value, equality in Fourier inversion forces the
same sign pattern for every nonzero coefficient on the support. Translations
between support points therefore act by one character on the whole function.

A non-affine set misses exactly one point of some affine plane. Testing against the
signed density of this plane gives a gap above one for the spectral norm of its indicator.

## Main results

* `Cslib.BitString.card_mul_card_fourierCoeff_ne_zero_eq_iff` classifies all extremizers.
* `Cslib.BitString.exists_affine_plane_of_not_affine` supplies a four-point witness.
* `Cslib.BitString.three_halves_le_sum_abs_fourierCoeff_of_not_affine` gives the gap.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercises 3.13 and 3.15.
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*}

private theorem affine_of_add_add {A : Set (ι → Bool)}
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z ∈ A) :
    ∃ V : AffineSubspace Bool (ι → Bool), (V : Set (ι → Bool)) = A := by
  refine ⟨⟨A, ?_⟩, rfl⟩
  intro c x y z hx hy hz
  change c • (x - y) + z ∈ A
  cases c
  · change (0 : Bool) • (x - y) + z ∈ A
    rwa [zero_smul, zero_add]
  · change (1 : Bool) • (x - y) + z ∈ A
    rw [one_smul, BitString.sub_eq_add]
    exact h x hx y hy z hz

private theorem add_add_mem_affine {V : AffineSubspace Bool (ι → Bool)}
    {x y z : ι → Bool} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) : x + y + z ∈ V := by
  have h : (1 : Bool) • (x - y) + z ∈ V := V.smul_vsub_vadd_mem' 1 hx hy hz
  rwa [one_smul, BitString.sub_eq_add] at h

variable [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ℝ}

private theorem sum_support_mul_chi (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    ∑ S with fourierCoeff f S ≠ 0, ∑ y with f y ≠ 0, f y * chi ℝ S (y + x) =
      2 ^ Fintype.card ι * f x := by
  have he (S : Finset ι) : ∑ y with f y ≠ 0, f y * chi ℝ S (y + x) =
      2 ^ Fintype.card ι * (fourierCoeff f S * chi ℝ S x) := by
    rw [sum_filter_of_ne fun y _ h => left_ne_zero_of_mul h, fourierCoeff_eq_sum,
      ← mul_assoc, mul_div_cancel₀ _ (by positivity), sum_mul]
    simp only [chi_add, mul_assoc]
  simp_rw [he]
  rw [← mul_sum, sum_filter_of_ne fun S _ h => left_ne_zero_of_mul h,
    sum_fourierCoeff_mul_chi]

private theorem aligned_of_card_mul_eq (x : ι → Bool) (hx : f x ≠ 0)
    (hm : ∀ y, |f y| ≤ |f x|)
    (h : #{y | f y ≠ 0} * #{S | fourierCoeff f S ≠ 0} = 2 ^ Fintype.card ι)
    {S : Finset ι} (hS : fourierCoeff f S ≠ 0) {y : ι → Bool} (hy : f y ≠ 0) :
    f y * chi ℝ S (y + x) = f x := by
  let F := univ.filter fun S => fourierCoeff f S ≠ 0
  let G := univ.filter fun y => f y ≠ 0
  have hb (T : Finset ι) (z : ι → Bool) :
      f z * chi ℝ T (z + x) * f x ≤ f x * f x := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_chi, mul_one, ← sq (f x), ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hm z) (abs_nonneg _)
  have he : ∑ T ∈ F, ∑ z ∈ G, f z * chi ℝ T (z + x) * f x =
      ∑ _T ∈ F, ∑ _z ∈ G, f x * f x := by
    have hc : (#G : ℝ) * #F = 2 ^ Fintype.card ι := by exact_mod_cast h
    simp only [← sum_mul, sum_const, nsmul_eq_mul]
    rw [sum_support_mul_chi, ← hc]
    ring
  have he' := (sum_eq_sum_iff_of_le fun T _ => sum_le_sum fun z _ => hb T z).mp he S
    (mem_filter.mpr ⟨mem_univ _, hS⟩)
  exact mul_right_cancel₀ hx ((sum_eq_sum_iff_of_le fun z _ => hb S z).mp he' y
    (mem_filter.mpr ⟨mem_univ _, hy⟩))

private theorem translate_of_aligned {d : ι → Bool} {c : ℝ}
    (h : ∀ S, fourierCoeff f S ≠ 0 → chi ℝ S d = c) (z : ι → Bool) :
    f (d + z) = c * f z := by
  rw [← sum_fourierCoeff_mul_chi f (d + z), ← sum_fourierCoeff_mul_chi f z, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : fourierCoeff f S = 0
  · simp [hS]
  · rw [chi_add, h S hS, mul_left_comm]

private theorem affine_support_of_card_mul_eq (hf : f ≠ 0)
    (h : #{y | f y ≠ 0} * #{S | fourierCoeff f S ≠ 0} = 2 ^ Fintype.card ι) :
    ∃ (V : AffineSubspace Bool (ι → Bool)) (T : Finset ι) (c : ℝ),
      (∀ y, y ∈ V ↔ f y ≠ 0) ∧ ∀ y ∈ V, f y = c * chi ℝ T y := by
  obtain ⟨x, -, hm⟩ := univ.exists_max_image (fun y => |f y|) univ_nonempty
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hf
  have hx : f x ≠ 0 := abs_pos.mp ((abs_pos.mpr hz).trans_le (hm z (mem_univ _)))
  have hi := sum_fourierCoeff_mul_chi f x
  obtain ⟨T, -, hT⟩ := exists_ne_zero_of_sum_ne_zero (hi.symm ▸ hx :
    ∑ S, fourierCoeff f S * chi ℝ S x ≠ 0)
  have ha {S} (hS : fourierCoeff f S ≠ 0) {y} (hy : f y ≠ 0) :=
    aligned_of_card_mul_eq x hx (fun u => hm u (mem_univ _)) h hS hy
  have ht (y : ι → Bool) (hy : f y ≠ 0) (w : ι → Bool) :
      f (y + x + w) = chi ℝ T (y + x) * f w :=
    translate_of_aligned (fun S hS => mul_left_cancel₀ hy
      ((ha hS hy).trans (ha (left_ne_zero_of_mul hT) hy).symm)) w
  have hs (y w : ι → Bool) (hy : f y ≠ 0) (hw : f w ≠ 0) : f (y + x + w) ≠ 0 := by
    rw [ht y hy]
    exact mul_ne_zero (abs_pos.mp (by rw [abs_chi]; exact one_pos)) hw
  obtain ⟨V, hV⟩ := affine_of_add_add (A := {y | f y ≠ 0}) fun u hu v hv w hw => by
    have he := hs (u + x + v) w (hs u v hu hv) hw
    rwa [add_right_comm u x v, BitString.add_cancel_right] at he
  have hv (y) : y ∈ V ↔ f y ≠ 0 := Set.ext_iff.mp hV y
  refine ⟨V, T, f x * chi ℝ T x, hv, fun y hy => ?_⟩
  have he := ht y ((hv y).mp hy) x
  rw [BitString.add_cancel_right, chi_add] at he
  rw [he]
  ring

private theorem aligned_of_affine {V : AffineSubspace Bool (ι → Bool)} {T : Finset ι} {c : ℝ}
    (hv : ∀ y, y ∈ V ↔ f y ≠ 0) (hp : ∀ y ∈ V, f y = c * chi ℝ T y)
    {S : Finset ι} (hS : fourierCoeff f S ≠ 0)
    {x y : ι → Bool} (hx : f x ≠ 0) (hy : f y ≠ 0) :
    f y * chi ℝ S (y + x) = f x := by
  have ht (z) : f (z + (y + x)) = chi ℝ T (y + x) * f z := by
    by_cases hz : z ∈ V
    · have he : z + (y + x) ∈ V := by
        rw [add_comm]
        exact add_add_mem_affine
          ((hv y).mpr hy) ((hv x).mpr hx) hz
      rw [hp _ he, hp _ hz, chi_add]
      ring
    · have hn : z + (y + x) ∉ V := by
        intro hh
        apply hz
        have he := add_add_mem_affine hh ((hv x).mpr hx) ((hv y).mpr hy)
        rwa [← add_assoc z y x, BitString.add_cancel_right, BitString.add_cancel_right] at he
      simp [not_ne_iff.mp (mt (hv _).mpr hn), not_ne_iff.mp (mt (hv _).mpr hz)]
  have he := fourierCoeff_comp_add f (y + x) S
  rw [funext ht, fourierCoeff_const_mul] at he
  rw [← mul_right_cancel₀ hS he, mul_comm, ← ht, ← add_assoc, BitString.add_self, zero_add]

/-- **Equality in the uncertainty principle** [O'Donnell, Exercise 3.15(d)][ODonnell2014].
A nonzero function attains equality precisely when its support is affine and its restriction
there is a constant multiple of a character. -/
theorem card_mul_card_fourierCoeff_ne_zero_eq_iff (hf : f ≠ 0) :
    #{y | f y ≠ 0} * #{S | fourierCoeff f S ≠ 0} = 2 ^ Fintype.card ι ↔
      ∃ (V : AffineSubspace Bool (ι → Bool)) (T : Finset ι) (c : ℝ),
        (∀ y, y ∈ V ↔ f y ≠ 0) ∧ ∀ y ∈ V, f y = c * chi ℝ T y := by
  refine ⟨affine_support_of_card_mul_eq hf, ?_⟩
  rintro ⟨V, T, c, hv, hp⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  have he := sum_support_mul_chi f x
  have hw (S : Finset ι) (hS : S ∈ univ.filter fun S => fourierCoeff f S ≠ 0) :
      ∑ y with f y ≠ 0, f y * chi ℝ S (y + x) = ∑ _y with f _y ≠ 0, f x :=
    sum_congr rfl fun y hy => aligned_of_affine hv hp (mem_filter.mp hS).2 hx (mem_filter.mp hy).2
  rw [sum_congr rfl hw] at he
  simp only [sum_const, nsmul_eq_mul, ← mul_assoc] at he
  rw [mul_comm]
  exact_mod_cast mul_right_cancel₀ (show f x ≠ 0 from hx) he

omit [Fintype ι] [DecidableEq ι] in
/-- A four-point set with zero sum is an affine plane. -/
private theorem affine_of_card_four {B : Finset (ι → Bool)} (hc : #B = 4)
    (hs : ∑ x ∈ B, x = 0) :
    ∃ V : AffineSubspace Bool (ι → Bool), (V : Set (ι → Bool)) = B := by
  classical
  apply affine_of_add_add
  intro x hx y hy z hz
  by_cases hxy : x = y
  · simpa [hxy] using hz
  by_cases hyz : y = z
  · simpa [hyz] using hx
  by_cases hxz : x = z
  · simpa [hxz, add_right_comm z y z] using hy
  let C : Finset (ι → Bool) := {x, y, z}
  have hC : C ⊆ B := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have hc' : #C = 3 := by simp [C, hxy, hxz, hyz]
  obtain ⟨w, hw⟩ := card_eq_one.mp (show #(B \ C) = 1 by rw [card_sdiff_of_subset hC, hc, hc'])
  have he := sum_sdiff hC (f := id)
  rw [hw, sum_singleton, id_eq, show ∑ i ∈ B, id i = 0 from hs] at he
  simp only [C, id_eq, sum_insert (show x ∉ ({y, z} : Finset (ι → Bool)) by simp [hxy, hxz]),
    sum_insert (show y ∉ ({z} : Finset (ι → Bool)) by simp [hyz]), sum_singleton] at he
  have h : x + y + z = w := by
    rw [add_assoc, ← BitString.add_cancel_left w (x + (y + z)), he, add_zero]
  rw [h]
  exact (mem_sdiff.mp (hw.symm ▸ mem_singleton_self w : w ∈ B \ C)).1

private theorem expect_uniformDensity_mul (B : Finset (ι → Bool)) (g : (ι → Bool) → ℝ) :
    𝔼 x, uniformDensity B x * g x = 𝔼 x ∈ B, g x := by
  simp only [Fintype.expect_eq_sum_div_card, uniformDensity, mul_assoc, ← mul_sum,
    sum_uniformMass_mul, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ _ (by positivity)

private theorem abs_plane_score (u v w : ℝ) (hu : |u| = 1) (hv : |v| = 1) (hw : |w| = 1) :
    |(u + (v + (w + u * v * w))) / 4 - 1 / 2 * (u * v * w)| = 1 / 2 := by
  rw [abs_eq zero_le_one] at hu hv hw
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    norm_num

/-- The printed exercise needs to exclude the empty set. It is not a coset in the sense
of [O'Donnell, §3.2, p. 72][ODonnell2014], but its indicator has spectral norm zero. -/
theorem empty_not_coset_and_sum_abs_fourierCoeff_eq_zero :
    (¬ ∃ (H : Submodule Bool (ι → Bool)) (a : ι → Bool),
      ∀ x, x ∈ (∅ : Finset (ι → Bool)) ↔ x + a ∈ H) ∧
    ∑ S, |fourierCoeff (fun x : ι → Bool => if x ∈ (∅ : Finset _) then 1 else 0) S| = 0 := by
  constructor
  · rintro ⟨H, a, h⟩
    exact notMem_empty a ((h a).mpr (by rw [BitString.add_self]; exact H.zero_mem))
  · simp [fourierCoeff_const]

/-- **The affine plane test** [O'Donnell, Exercise 3.13(a–c)][ODonnell2014]. Every
non-affine set (excluding the empty set as above) contains three points of an affine plane
`B` but misses its fourth point
`b`. The signed density in the exercise pairs to `3/4` with the indicator, and every
Fourier coefficient has magnitude `1/2`. -/
theorem exists_affine_plane_of_not_affine (A : Finset (ι → Bool))
    (h : ¬ ∃ V : AffineSubspace Bool (ι → Bool), (V : Set (ι → Bool)) = A) :
    ∃ (B : Finset (ι → Bool)) (b : ι → Bool), #B = 4 ∧
      (∃ V : AffineSubspace Bool (ι → Bool), (V : Set (ι → Bool)) = B) ∧
      b ∈ B ∧ b ∉ A ∧ B.erase b ⊆ A ∧
      let ψ := fun x => uniformDensity B x - 1 / 2 * uniformDensity {b} x
      (∀ S, |fourierCoeff ψ S| = 1 / 2) ∧
        (𝔼 x, ψ x * (if x ∈ A then 1 else 0)) = 3 / 4 := by
  have hn : ¬ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z ∈ A :=
    fun ha => h (affine_of_add_add (A := (A : Set (ι → Bool))) ha)
  push Not at hn
  obtain ⟨x, hx, y, hy, z, hz, hb⟩ := hn
  let b := x + y + z
  change b ∉ A at hb
  have hxy : x ≠ y := fun e => hb (by simpa [b, e] using hz)
  have hyz : y ≠ z := fun e => hb (by simpa [b, e] using hx)
  have hxz : x ≠ z := fun e => hb (by simpa [b, e, add_right_comm z y z] using hy)
  have hxb : x ≠ b := ne_of_mem_of_not_mem hx hb
  have hyb : y ≠ b := ne_of_mem_of_not_mem hy hb
  have hzb : z ≠ b := ne_of_mem_of_not_mem hz hb
  let B : Finset (ι → Bool) := {x, y, z, b}
  have hc : #B = 4 := by simp [B, hxy, hxz, hyz, hxb, hyb, hzb]
  have he (g : (ι → Bool) → ℝ) :
      ∑ a ∈ B, g a = g x + (g y + (g z + g b)) := by
    simp [B, hxy, hxz, hyz, hxb, hyb, hzb]
  have hs : ∑ a ∈ B, a = 0 := by
    simp [B, hxy, hxz, hyz, hxb, hyb, hzb, ← add_assoc, show x + y + z = b from rfl]
  refine ⟨B, b, hc, affine_of_card_four hc hs, by simp [B], hb, ?_, ?_, ?_⟩
  · intro a ha
    simp only [B, mem_erase, mem_insert, mem_singleton] at ha
    rcases ha with ⟨hne, rfl | rfl | rfl | rfl⟩ <;> first | assumption | contradiction
  · intro S
    rw [fourierCoeff_sub, fourierCoeff_const_mul, fourierCoeff, fourierCoeff,
      expect_uniformDensity_mul, expect_uniformDensity_mul, expect_singleton,
      expect_eq_sum_div_card, he, hc, Nat.cast_ofNat]
    simp only [b, chi_add]
    exact abs_plane_score _ _ _ (abs_chi ..) (abs_chi ..) (abs_chi ..)
  · simp only [sub_mul, mul_assoc, expect_sub_distrib, ← mul_expect, expect_uniformDensity_mul]
    rw [expect_singleton, expect_eq_sum_div_card, he, hc]
    simp only [hx, hy, hz, hb, ↓reduceIte]
    norm_num

/-- **Spectral gap for indicators** [O'Donnell, Exercise 3.13(c)][ODonnell2014].
The indicator of a nonempty set that is not a coset has Fourier one-norm at least `3/2`.
Mathlib includes the empty set among affine subspaces, so the premise excludes it. -/
theorem three_halves_le_sum_abs_fourierCoeff_of_not_affine (A : Finset (ι → Bool))
    (h : ¬ ∃ V : AffineSubspace Bool (ι → Bool), (V : Set (ι → Bool)) = A) :
    3 / 2 ≤ ∑ S, |fourierCoeff (fun x => if x ∈ A then 1 else 0) S| := by
  obtain ⟨B, b, -, -, -, -, -, hψ, he⟩ := exists_affine_plane_of_not_affine A h
  let g := fun x => if x ∈ A then (1 : ℝ) else 0
  have hu : 3 / 4 ≤ 1 / 2 * ∑ S, |fourierCoeff g S| := by
    rw [← he, expect_mul_eq_sum_fourierCoeff_mul, mul_sum]
    refine sum_le_sum fun S _ => (le_abs_self _).trans_eq ?_
    rw [abs_mul, hψ S]
  linarith

-- Three vertices of the square miss their ternary sum.
private example :
    let A : Finset (Bool → Bool) := {0, id, Bool.not}
    3 / 2 ≤ ∑ S, |fourierCoeff (fun x => if x ∈ A then 1 else 0) S| := by
  intro A
  apply three_halves_le_sum_abs_fourierCoeff_of_not_affine
  rintro ⟨V, hV⟩
  have he (x) : x ∈ V ↔ x ∈ A := Set.ext_iff.mp hV x
  have h := add_add_mem_affine ((he 0).mpr (by decide)) ((he id).mpr (by decide))
    ((he Bool.not).mpr (by decide))
  exact (show (0 : Bool → Bool) + id + Bool.not ∉ A by decide) ((he _).mp h)

end Cslib.BitString
