/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod

import CslibFrontier.Foundations.Data.Finset.OffDiag
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Symmetric pair and degree-three off-diagonal finite sum decompositions

Decomposes symmetric double sums into strict-order and diagonal parts
(`Cslib.ForMathlib.Finset.sum_lt_symm_eq`), bridges `s.offDiag` sums with filtered double sums
(`Cslib.ForMathlib.Finset.sum_offDiag_eq_sum_ite_ne`), and expands `(∑ i ∈ s, a i) ^ 3` into
diagonal, `3`-fold mixed pair, and pairwise-distinct triple sums
(`Cslib.ForMathlib.Finset.sum_cube_eq_split`).

## Main results

* `Cslib.ForMathlib.Finset.sum_offDiag_eq_sum_ite_ne`: converts a sum over `s.offDiag` into a
  nested sum over `s` with `if i ≠ j`.
* `Cslib.ForMathlib.Finset.sum_lt_symm_eq`: `2 * ∑ i ∈ s, ∑ j ∈ s, if i < j then g i j else 0`
  equals `(∑ i ∈ s, ∑ j ∈ s, g i j) - ∑ i ∈ s, g i i` for symmetric `g`.
* `Cslib.ForMathlib.Finset.sum_cube_eq_split`: expands `(∑ i ∈ s, a i) ^ 3` by equality pattern.
-/

public section

open Finset

namespace Cslib.ForMathlib.Finset

/-- Rewrite a sum over `s.offDiag` as a nested sum over `s` guarded by `i ≠ j`. -/
theorem sum_offDiag_eq_sum_ite_ne {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s : Finset α) (f : α → α → M) :
    ∑ p ∈ s.offDiag, f p.1 p.2 = ∑ i ∈ s, ∑ j ∈ s, if i ≠ j then f i j else 0 := by
  have h : s.offDiag = (s ×ˢ s).filter fun p : α × α => p.1 ≠ p.2 := by
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]
    tauto
  rw [h, Finset.sum_filter, ← Finset.sum_product' (f := fun i j => if i ≠ j then f i j else 0)]

/-- Twice the strict-upper-triangular sum of a symmetric matrix equals the full sum minus the
diagonal. -/
theorem sum_lt_symm_eq {ι R : Type*} [LinearOrder ι] [CommRing R]
    (s : Finset ι) (g : ι → ι → R) (hsym : ∀ i j, g i j = g j i) :
    2 * (∑ i ∈ s, ∑ j ∈ s, if i < j then g i j else 0) =
      (∑ i ∈ s, ∑ j ∈ s, g i j) - ∑ i ∈ s, g i i := by
  have hsplit : ∀ i j : ι,
      (if i < j then g i j else 0) + (if j < i then g i j else 0) +
        (if i = j then g i j else 0) = g i j := fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt, h.ne]
    · simp
    · simp [h, h.not_gt, h.ne']
  have htot :
      (∑ i ∈ s, ∑ j ∈ s, if i < j then g i j else 0) +
      (∑ i ∈ s, ∑ j ∈ s, if j < i then g i j else 0) +
      (∑ i ∈ s, ∑ j ∈ s, if i = j then g i j else 0) =
        ∑ i ∈ s, ∑ j ∈ s, g i j := by
    simp_rw [← Finset.sum_add_distrib, hsplit]
  have hswap :
      (∑ i ∈ s, ∑ j ∈ s, if j < i then g i j else 0) =
        ∑ i ∈ s, ∑ j ∈ s, if i < j then g i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]
  have hdiag : (∑ i ∈ s, ∑ j ∈ s, if i = j then g i j else 0) = ∑ i ∈ s, g i i :=
    Finset.sum_congr rfl fun i hi => by simp [hi]
  rw [← htot, hswap, hdiag]
  ring

/-- Decompose `(∑ i ∈ s, a i) ^ 3` into diagonal cubes, `3` times off-diagonal `a i ^ 2 * a j`
pairs, and pairwise-distinct triples. -/
theorem sum_cube_eq_split {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (s : Finset ι) (a : ι → R) :
    (∑ i ∈ s, a i) ^ 3 = (∑ i ∈ s, a i ^ 3) +
      3 * (∑ i ∈ s, ∑ j ∈ s, if i ≠ j then a i ^ 2 * a j else 0) +
      (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then a i * a j * a k else 0) := by
  have h1 : (∑ i ∈ s, a i ^ 2) * ∑ k ∈ s, a k =
      (∑ i ∈ s, a i ^ 3) + ∑ p ∈ s.offDiag, a p.1 ^ 2 * a p.2 := by
    rw [Finset.sum_mul_sum_eq_sum_mul_add_sum_offDiag]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hswap : (∑ p ∈ s.offDiag, a p.1 * a p.2 ^ 2) = ∑ p ∈ s.offDiag, a p.1 ^ 2 * a p.2 :=
    Finset.sum_bij (fun p _ => p.swap)
      (fun p hp => by rw [Finset.mem_offDiag] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩)
      (fun _ _ _ _ h => Prod.swap_inj.1 h)
      (fun p hp => ⟨p.swap,
        by rw [Finset.mem_offDiag] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩, Prod.swap_swap p⟩)
      (fun _ _ => mul_comm _ _)
  have h2 : (∑ p ∈ s.offDiag, a p.1 * a p.2) * ∑ k ∈ s, a k =
      2 * (∑ p ∈ s.offDiag, a p.1 ^ 2 * a p.2) +
        ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then a i * a j * a k else 0 := by
    rw [Finset.sum_mul]
    have hterm : ∀ p ∈ s.offDiag, a p.1 * a p.2 * (∑ k ∈ s, a k) =
        a p.1 ^ 2 * a p.2 + a p.1 * a p.2 ^ 2 +
          ∑ k ∈ s, if p.1 ≠ k ∧ p.2 ≠ k then a p.1 * a p.2 * a k else 0 := by
      intro ⟨i, j⟩ hp
      rw [Finset.mem_offDiag] at hp
      rcases hp with ⟨hi, hj, hij⟩
      rw [← Finset.add_sum_erase s a hi,
        ← Finset.add_sum_erase (s.erase i) a (Finset.mem_erase.2 ⟨hij.symm, hj⟩)]
      have htri : (∑ k ∈ (s.erase i).erase j, a k) =
          ∑ k ∈ s, if i ≠ k ∧ j ≠ k then a k else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
        simp only [Finset.mem_erase, Finset.mem_filter, ne_eq]
        tauto
      rw [htri, mul_add, mul_add, Finset.mul_sum]
      have hite : ∀ k : ι, a i * a j * (if i ≠ k ∧ j ≠ k then a k else 0) =
          if i ≠ k ∧ j ≠ k then a i * a j * a k else 0 := fun k => by split_ifs <;> ring
      simp_rw [hite]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, hswap,
      ← two_mul]
    congr 1
    rw [sum_offDiag_eq_sum_ite_ne s
      (fun i j => ∑ k ∈ s, if i ≠ k ∧ j ≠ k then a i * a j * a k else 0)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [hij]
    · exact (Finset.sum_eq_zero fun k _ => by simp [hij]).symm
  rw [pow_succ, sq_sum_eq_sum_sq_add_sum_offDiag, add_mul, h1, h2, ← sum_offDiag_eq_sum_ite_ne]
  ring

end Cslib.ForMathlib.Finset
