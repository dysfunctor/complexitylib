/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.List
public import Mathlib.Algebra.Ring.BooleanRing

/-!
# Pointwise XOR cancellation and flip with replicated constant bits

Pointwise `Bool.xor` cancels any list of bits with itself (`zipWith_xor_self`), preserves any list
of bits when zipped on the left or right with an equally long list of `false` bits
(`zipWith_xor_replicate_false_left`, `zipWith_xor_replicate_false_right`), and flips any nonempty
list when zipped on the left or right with `true` bits
(`zipWith_xor_replicate_true_ne_left`, `zipWith_xor_replicate_true_ne_right`).

## Main results

* `Cslib.BitString.zipWith_xor_self`: pointwise XOR of a bit list with itself yields all `false`
  bits of the same length.
* `Cslib.BitString.zipWith_xor_replicate_false_left`: pointwise XOR on the left with all-false bits
  preserves any bit list.
* `Cslib.BitString.zipWith_xor_replicate_false_right`: pointwise XOR on the right with all-false
  bits preserves any bit list.
* `Cslib.BitString.zipWith_xor_replicate_true_ne_left`: pointwise XOR on the left with all-true bits
  differs from any nonempty bit list.
* `Cslib.BitString.zipWith_xor_replicate_true_ne_right`: pointwise XOR on the right with all-true
  bits differs from any nonempty bit list.
* `Cslib.BitString.getD_zipWith_xor`: defaulted `false`-padded indexing commutes with pointwise
  `Bool.xor` on equal-length bit lists.
* `Cslib.BitString.ofList_zipWith_xor`: fixed-width views turn pointwise XOR of equal-length bit
  lists into addition in `BitString N`.
-/

public section

namespace Cslib.BitString

/-- Pointwise XOR of a bit list with itself yields all `false` bits of the same length. -/
theorem zipWith_xor_self (w : List Bool) :
    List.zipWith Bool.xor w w = List.replicate w.length false := by
  simp only [List.zipWith_self, bne_self_eq_false, List.map_const']

/-- Pointwise XOR with all-false bits on the left preserves any bit list. -/
theorem zipWith_xor_replicate_false_left :
    ∀ w : List Bool, List.zipWith Bool.xor (List.replicate w.length false) w = w
  | [] => rfl
  | b :: w => by simp [List.replicate_succ, zipWith_xor_replicate_false_left w]

/-- Pointwise XOR with all-false bits on the right preserves any bit list. -/
theorem zipWith_xor_replicate_false_right :
    ∀ w : List Bool, List.zipWith Bool.xor w (List.replicate w.length false) = w
  | [] => rfl
  | b :: w => by simp [List.replicate_succ, zipWith_xor_replicate_false_right w]

/-- Pointwise XOR with all-true bits on the left flips any nonempty bit list. -/
theorem zipWith_xor_replicate_true_ne_left :
    ∀ w : List Bool, w ≠ [] → List.zipWith Bool.xor (List.replicate w.length true) w ≠ w
  | [], h => (h rfl).elim
  | b :: _, _ => by cases b <;> simp [List.replicate_succ]

/-- Pointwise XOR with all-true bits on the right flips any nonempty bit list. -/
theorem zipWith_xor_replicate_true_ne_right (w : List Bool) (hw : w ≠ []) :
    List.zipWith Bool.xor w (List.replicate w.length true) ≠ w := by
  rw [List.zipWith_comm]
  simpa only [Bool.xor_comm] using zipWith_xor_replicate_true_ne_left w hw

/-- Defaulted `false`-padded indexing commutes with pointwise `Bool.xor` on equal-length bit
lists. -/
theorem getD_zipWith_xor {u v : List Bool} {i : ℕ} (h : u.length = v.length) :
    (u.zipWith Bool.xor v).getD i false = (u.getD i false ^^ v.getD i false) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  by_cases hi : i < u.length
  · simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi)]
  · simp [List.getElem?_eq_none (Nat.not_lt.mp hi), List.getElem?_eq_none (h ▸ Nat.not_lt.mp hi)]

/-- The fixed-width view of the pointwise XOR of equal-length bit lists is the sum of their
fixed-width views in `BitString N`. -/
theorem ofList_zipWith_xor {N : ℕ} {u v : List Bool} (h : u.length = v.length) :
    ofList N (u.zipWith Bool.xor v) = ofList N u + ofList N v :=
  funext fun _ => by
    simp only [ofList, Pi.add_apply, Bool.add_eq_xor]
    exact getD_zipWith_xor h

end Cslib.BitString
