/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
import CslibFrontier.Computability.DecisionTree.Fourier

/-!
# Decision lists are linear threshold functions

Prepending a rule adds a linear score that vanishes when the rule fails and
dominates the score of the remaining list when the rule fires.

## Main results

* `Cslib.DecisionTree.IsDecisionList.isPTF_one` gives a strict linear threshold representation.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 3.23.
-/

public section

namespace Cslib.DecisionTree

open Finset BitString

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem isPTF_one_prepend {f : (ι → Bool) → Bool} (hf : IsPTF 1 f)
    (i : ι) (a b : Bool) : IsPTF 1 (fun x => if x i = a then b else f x) := by
  obtain ⟨p, hd, hp⟩ := isPTF_iff.mp hf
  obtain ⟨y, -, hy⟩ := univ.exists_max_image (fun x => |p x|) univ_nonempty
  let q (c : Bool) := if c = a then signVal b * (|p y| + 1) else 0
  refine isPTF_iff.mpr ⟨fun x => p x + q (x i), fun S hS => ?_, fun x => ?_⟩
  · rw [fourierCoeff_add, hd S hS, zero_add]
    have h := fourierCoeff_eq_zero_of_depth_lt q (node i (leaf false) (leaf true))
      (S := S) hS
    simpa [eval_node] using h
  · by_cases hx : x i = a
    · simp only [q, hx, ↓reduceIte, mul_add, ← mul_assoc, signVal_mul_self, one_mul]
      have h : |signVal b * p x| ≤ |p y| := by
        rw [abs_mul, abs_signVal, one_mul]
        exact hy x (mem_univ _)
      linarith [(abs_le.mp h).1]
    · simpa [q, hx] using hp x

omit [Fintype ι] [DecidableEq ι] in
private theorem exists_eq_leaf_of_leafCount_eq_one {t : DecisionTree ι Bool}
    (h : t.leafCount = 1) : ∃ b, t = leaf b := by
  cases t with
  | leaf b => exact ⟨b, rfl⟩
  | node i l r =>
    have hl := l.leafCount_pos
    have hr := r.leafCount_pos
    rw [leafCount] at h
    omega

/-- **Decision lists are linear threshold functions** [O'Donnell, Exercise 3.23][ODonnell2014].
The construction works even with repeated queries. -/
theorem IsDecisionList.isPTF_one {t : DecisionTree ι Bool} (h : t.IsDecisionList) :
    IsPTF 1 t.eval := by
  induction t with
  | leaf b =>
    refine isPTF_iff.mpr ⟨fun _ => signVal b, fun S hS => ?_, fun x => ?_⟩
    · rw [fourierCoeff_const, ite_eq_right (show S ≠ ∅ by rintro rfl; simp at hS)]
    · rw [eval_leaf, signVal_mul_self]
      exact one_pos
  | node i l r ihl ihr =>
    rcases h with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · obtain ⟨b, rfl⟩ := exists_eq_leaf_of_leafCount_eq_one hl
      convert isPTF_one_prepend (ihr hr) i false b using 1
      funext x
      cases hx : x i <;> simp [hx]
    · obtain ⟨b, rfl⟩ := exists_eq_leaf_of_leafCount_eq_one hr
      convert isPTF_one_prepend (ihl hl) i true b using 1
      funext x
      cases hx : x i <;> simp [hx]

end Cslib.DecisionTree
