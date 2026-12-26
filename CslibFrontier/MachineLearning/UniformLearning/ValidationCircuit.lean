/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.Validation
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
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
* `winner_eq_selectBest` identifies the circuit with the best-of-k selection rule.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.6, pp. 89–90.
-/

public section

namespace Cslib.MachineLearning.UniformLearning.Validation

open Turing.MultiTapeTM BitString QueryLearner Circuits

/-- A shared validation table and a list of candidate circuit codes. -/
structure Description where
  /-- Labeled constants used to resolve the selection. -/
  validation : List (List Bool × Bool)
  /-- Framed De Morgan gate lists and output wires in trial order. -/
  candidates : List (List Bool)

/-- The framed table followed by the coded candidates. -/
enc_structure encDescription : Description where
  validation : encRows, candidates : (encList encBits)

/-- Evaluate a framed De Morgan circuit prefix on the supplied input. -/
@[expose] def runCode (p : List Bool × List Bool) : Bool :=
  Boolean.evalCircuitWord (p.1 ++ p.2)

/-- Circuit evaluation for the concrete codes used by both algorithms. -/
theorem computableInPolyTime_runCode :
    ComputableInPolyTime runCode encEval encBool := by
  unfold runCode encEval
  exact Boolean.computableInPolyTime_evalCircuitWord.comp
    (f := Boolean.evalCircuitWord) (g := fun p : List Bool × List Bool => p.1 ++ p.2) (by polytime)

/-- The evaluator agrees with circuit semantics on every well-formed prefix. -/
theorem runCode_evalPrefix {n : ℕ} (C : Circuit Boolean.signature n 1) (x : BitString n) :
    runCode (Boolean.evalPrefix C, List.ofFn x) = C.eval Boolean.interpretation x 0 := by
  rw [Bool.eq_iff_iff, runCode, ← Boolean.mem_circuitEvalLanguage_iff]
  exact Boolean.mem_circuitEvalLanguage_evalPrefix _ _

variable {eval : List Bool × List Bool → Bool} {n k m : ℕ}

private def better (eval : List Bool × List Bool → Bool) (xs : List (List Bool × Bool))
    (a b : List Bool) : List Bool :=
  if score eval a xs < score eval b xs then b else a

/-- Keep the first candidate with maximal validation score. -/
def winner (eval : List Bool × List Bool → Bool) (p : Description) :=
  p.candidates.foldl (better eval p.validation) (p.candidates.headD [])

/-- The selector can be resolved in polynomial time using the given evaluator. -/
theorem computableInPolyTime_winner (he : ComputableInPolyTime eval encEval encBool) :
    ComputableInPolyTime (winner eval) encDescription encBits := by
  unfold encEval at he
  have hs : ComputableInPolyTime
      (fun p : (List (List Bool × Bool) × List Bool) × List Bool => better eval p.1.1 p.1.2 p.2)
      (encProd (encProd encRows encBits) encBits) encBits := by
    unfold better score encRows
    polytime
  open ComputableInPolyTime in
    refine foldlWith_inv (par := Description.validation)
      (list := Description.candidates)
      (init := fun p : Description => p.candidates.headD []) (step := better eval)
      (encP := encRows) (encL := encList encBits) (encA := encBits)
      (by polytime) (by polytime) (by polytime) hs
      (fun p acc => acc = [] ∨ acc ∈ p.candidates) ?_ ?_
      (size := fun p => (encDescription p).length)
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
        p.candidates _ h).trans (length_le_encProd_right encRows (encList encBits)
          (p.validation, p.candidates))

private theorem fold_better (xs : List (List Bool × Bool))
    (code : Fin k → List Bool)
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

/-- The selector returns the exact original code at the index chosen by the
statistical best-of-k theorem, including tie breaking. -/
theorem winner_eq_selectBest [NeZero k]
    (f : BooleanFunction n) (x : Fin m → BitString n) (code : Fin k → List Bool) :
    winner eval ⟨rows f x, List.ofFn code⟩ =
      code (selectBest f (fun j y => eval (code j, List.ofFn y)) x) := by
  let s := fun j => agreeCount f (fun y => eval (code j, List.ofFn y)) x
  have hs (j) : score eval (code j) (rows f x) = s j :=
    score_rows _ _ _ _ (fun _ => rfl)
  unfold winner selectBest
  rw [List.ofFn_eq_map]
  cases hj : List.finRange k with
  | nil => exact False.elim (by simpa [hj] using List.mem_finRange (0 : Fin k))
  | cons i js =>
    have hn : (i :: js).argmax s ≠ none := by simp
    obtain ⟨j, h⟩ := Option.ne_none_iff_exists'.mp hn
    change ((i :: js).map code).foldl _ _ = code (((i :: js).argmax s).getD 0)
    simp only [List.map_cons, List.headD_cons, List.foldl_cons]
    rw [show better eval (rows f x) (code i) (code i) = code i by simp [better],
      fold_better _ _ _ hs]
    change code (((i :: js).argmax s).getD i) = _
    rw [h]
    rfl

end Cslib.MachineLearning.UniformLearning.Validation
