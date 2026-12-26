/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, finite sums over assignments)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Summing assignments on finite sets of variables

A weight that splits over disjoint sets gives a product of sums. If it ignores some variables,
each ignored variable contributes the cardinality of its alphabet, even for an empty alphabet.
-/

public section

namespace Cslib.ForMathlib.Fintype

variable {ι R : Type*} [DecidableEq ι] {s t : Finset ι}

/-- Sum a product of independent weights by splitting assignments on the two disjoint domains.
The alphabets may vary by coordinate. The order of the two factors is preserved. -/
theorem sum_piFinsetUnion_mul [NonUnitalNonAssocSemiring R] (α : ι → Type*)
    [∀ i, Fintype (α i)] (hd : Disjoint s t)
    {f : ((i : ↥(s ∪ t)) → α i) → R} {g : ((i : s) → α i) → R} {h : ((i : t) → α i) → R}
    (hf : ∀ x y, f (Equiv.piFinsetUnion α hd (x, y)) = g x * h y) :
    ∑ z, f z = (∑ x, g x) * ∑ y, h y := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.piFinsetUnion α hd) _ _ fun p => (hf p.1 p.2).symm).symm

/-- A weight determined by the restriction to `s ⊆ t` is counted once per assignment on `t \ s`. -/
theorem sum_piFinset_eq_card_pow_mul [Semiring R] {D : Type*} [Fintype D] (hst : s ⊆ t)
    {f : (t → D) → R} {g : (s → D) → R}
    (hf : ∀ x y, (∀ i (hi : i ∈ s), x ⟨i, hst hi⟩ = y ⟨i, hi⟩) → f x = g y) :
    ∑ x, f x = (Fintype.card D : R) ^ (t \ s).card * ∑ y, g y := by
  have hd : Disjoint (t \ s) s := disjoint_sdiff_self_left
  have hu : (t \ s) ∪ s = t := Finset.sdiff_union_of_subset hst
  generalize t \ s = u at hd hu ⊢
  subst t
  have H := sum_piFinsetUnion_mul (fun _ => D) hd (f := f) (g := fun _ => 1) (h := g)
    fun _ y => (hf _ y fun _ hi => Equiv.piFinsetUnion_right _ hd hi _).trans (one_mul _).symm
  simpa using H

end Cslib.ForMathlib.Fintype
