/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.Validation
public import Cslib.Computability.Circuit.Boolean.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.FinRange

/-!
# A circuit description with a validation selector

A description carries candidate circuits and a shared table of labeled constants.
Its decoder keeps the first candidate maximizing the number of agreements.
The selector is independent of the input to the circuit. It can be resolved once
by a polynomial-time machine, yielding an ordinary candidate code.

## Main results

* `computableInPolyTime_winner` certifies the decoder.
* `decode_eq_selectBest` identifies the circuit with the best-of-k selection rule.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.6, pp. 89–90.
-/

public section

namespace Cslib.MachineLearning.UniformLearning.Validation

open Turing.MultiTapeTM BitString QueryLearner Circuits

/-- A shared validation table and a list of candidate circuit codes. -/
abbrev Description := List Row × List (List Bool)

/-- Encoding of the validation table. -/
abbrev encRows := encList (encProd encBits encBool)

/-- The framed table followed by the coded candidates. -/
abbrev encDescription := encProd encRows (encList encBits)

variable {eval : List Bool × List Bool → Bool} {n k m : ℕ}

private def better (eval : List Bool × List Bool → Bool) (xs : List Row)
    (a b : List Bool) : List Bool :=
  if score eval a xs < score eval b xs then b else a

/-- Keep the first candidate with maximal validation score. -/
def winner (eval : List Bool × List Bool → Bool) (p : Description) :=
  p.2.foldl (better eval p.1) (p.2.headD [])

/-- Read a description as a circuit in the base learner's representation. -/
@[expose] def decode (eval : List Bool × List Bool → Bool)
    (circuit : List Bool → Circuit Boolean.signature n 1) (p : Description) :=
  circuit (winner eval p)

/-- The selector can be resolved in polynomial time using the given evaluator. -/
theorem computableInPolyTime_winner (he : ComputableInPolyTime eval encEval encBool) :
    ComputableInPolyTime (winner eval) encDescription encBits := by
  unfold encEval at he
  have hs : ComputableInPolyTime
      (fun p : (List Row × List Bool) × List Bool => better eval p.1.1 p.1.2 p.2)
      (encProd (encProd encRows encBits) encBits) encBits := by
    unfold better score encRows
    polytime
  open ComputableInPolyTime in
    refine foldlWith_inv (par := Prod.fst) (list := Prod.snd)
      (init := fun p : Description => p.2.headD []) (step := better eval)
      (fst encRows (encList encBits)) (snd encRows (encList encBits)) (by polytime) hs
      (fun p acc => acc = [] ∨ acc ∈ p.2) ?_ ?_ (size := fun p => (encDescription p).length)
      .self ?_
  · rintro ⟨xs, _ | ⟨a, as⟩⟩ <;> simp
  · intro p acc a ha ih
    unfold better
    split
    · exact Or.inr ha
    · exact ih
  · rintro p acc (rfl | h)
    · simp
    · exact (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
        p.2 _ h).trans (length_le_encProd_right encRows (encList encBits) p)

private theorem fold_better (xs : List Row) (code : Fin k → List Bool)
    (s : Fin k → ℕ) (hs : ∀ j, score eval (code j) xs = s j)
    (js : List (Fin k)) (i : Fin k) :
    (js.map code).foldl (better eval xs) (code i) =
      code ((js.foldl (List.argAux fun b c => s c < s b) (some i)).getD i) := by
  induction js generalizing i with
  | nil => rfl
  | cons j js ih =>
    have hd (i a b : Fin k) :
        (js.foldl (List.argAux fun b c => s c < s b) (some i)).getD a =
        (js.foldl (List.argAux fun b c => s c < s b) (some i)).getD b := by
      cases h : js.foldl _ (some i)
      · simp at h
      · rfl
    simp only [List.map_cons, List.foldl_cons, List.argAux, better, hs]
    split
    · rw [ih, hd j j i]
    · exact ih i

/-- The decoded circuit is exactly the candidate selected by the statistical
best-of-k theorem, including tie breaking. -/
theorem decode_eq_selectBest [NeZero k] (circuit : List Bool → Circuit Boolean.signature n 1)
    (he : ∀ h (x : BitString n),
      eval (h, List.ofFn x) = (circuit h).eval Boolean.interpretation x 0)
    (f : BooleanFunction n) (x : Fin m → BitString n) (code : Fin k → List Bool) :
    decode eval circuit (rows f x, List.ofFn code) =
      circuit (code (selectBest f (fun j y =>
        (circuit (code j)).eval Boolean.interpretation y 0) x)) := by
  let s := fun j => agreeCount f (fun y =>
    (circuit (code j)).eval Boolean.interpretation y 0) x
  have hs (j) : score eval (code j) (rows f x) = s j :=
    score_rows _ _ _ _ (he _)
  unfold decode winner selectBest
  rw [List.ofFn_eq_map]
  cases hj : List.finRange k with
  | nil => exact False.elim (by simpa [hj] using List.mem_finRange (0 : Fin k))
  | cons i js =>
    have hn : (i :: js).argmax s ≠ none := by simp
    obtain ⟨j, h⟩ := Option.ne_none_iff_exists'.mp hn
    change circuit (((i :: js).map code).foldl _ _) = circuit (code (((i :: js).argmax s).getD 0))
    simp only [List.map_cons, List.headD_cons, List.foldl_cons]
    rw [show better eval (rows f x) (code i) (code i) = code i by simp [better],
      fold_better _ _ _ hs]
    change circuit (code (((i :: js).argmax s).getD i)) = _
    rw [h]
    rfl

end Cslib.MachineLearning.UniformLearning.Validation
