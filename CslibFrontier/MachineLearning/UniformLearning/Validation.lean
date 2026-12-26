/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.EmpiricalTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.MachineLearning.UniformLearning.BestOf
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Validation of a hypothesis on fresh uniform examples

## Main results

* `computableInO_check` tests the agreement count in linear time in the batch size.
* `check_failure_le` gives both guarantees of Exercise 3.40(a).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.6, p. 89.
-/

public section

namespace Cslib.MachineLearning.UniformLearning.Validation

open Turing.MultiTapeTM BitString Cslib.Probability QueryLearner

variable {n m : ℕ}

/-- The framed hypothesis code followed by its evaluation argument. -/
abbrev encEval := encProd encBits encBits

/-- A table of framed labeled examples, each with a framed point and a label bit. -/
abbrev encRows := encList (encProd encBits encBool)

/-- Data for checking a given hypothesis. -/
structure Test where
  /-- Required number of matches. -/
  cutoff : ℕ
  /-- Code of the hypothesis under test. -/
  code : List Bool
  /-- Fresh labeled examples. -/
  samples : List (List Bool × Bool)

/-- A framed binary minimum agreement count, framed code and test examples. -/
enc_structure encCheck : Test where
  cutoff : encNat, code : encBits, samples : encRows

/-- Present labeled observations at the specified points. -/
@[expose] def rows (f : BooleanFunction n) (x : Fin m → BitString n) :
    List (List Bool × Bool) :=
  List.ofFn fun j => (List.ofFn (x j), f (x j))

/-- Count agreements of a coded classifier with a batch of labeled examples. -/
@[expose] def score (eval : List Bool × List Bool → Bool) (h : List Bool)
    (xs : List (List Bool × Bool)) : ℕ :=
  (xs.map fun a => decide (eval (h, a.1) = a.2)).count true

/-- Check whether the agreement count reaches the supplied cutoff. -/
@[expose] def check (eval : List Bool × List Bool → Bool) (p : Test) :=
  decide (p.cutoff ≤ score eval p.code p.samples)

/-- Cost of reading the input and streaming the agreement count. -/
@[expose] def checkTime (d : ℕ) (p : Test) :=
  (encCheck p).length + tallyTime d (p.code, p.samples)

variable {eval : List Bool × List Bool → Bool}

open ComputableInOWithOutput in
/-- A machine for testing hypotheses, given a polynomial-time circuit evaluator.
It converts the unary tally to binary and compares two binary numbers in linear time. -/
theorem computableInO_check (he : ComputableInPolyTime eval encEval encBool) :
    ∃ d, ComputableInOWithOutput (check eval) encCheck encBool (checkTime d) (checkTime d) := by
  have ha : ComputableInPolyTime
      (fun p : List Bool × List Bool × Bool => decide (eval (p.1, p.2.1) = p.2.2))
      (encProd encBits (encProd encBits encBool)) encBool := by
    unfold encEval at he
    polytime
  obtain ⟨d, hd⟩ := computableInO_exampleCount _ ha
  have hu : ComputableInOWithOutput (fun n : ℕ => n) encUnary encNat
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
    simpa [encUnary_apply] using unaryToNat
  have hc := (hu.comp_linear hd).comp (snd encNat encCoefficientBatch)
  have h := ComputableInDegree.natLe.inO_one.comp_linear
    ((fst encNat encCoefficientBatch).prod hc)
  have hp := h.of_encIn_eq (encD := encCheck)
    (fun p => (p.cutoff, p.code, p.samples)) (fun _ => rfl)
  refine ⟨d, hp.mono 2 ?_ ?_⟩ <;> rintro ⟨r, w, xs⟩ <;>
    simp only [Function.comp_apply, checkTime, encCheck_apply, encCheckFields, encRows,
      encCoefficientBatch] <;> omega

/-- Encoded width of a single labeled example. -/
theorem row_length (f : BooleanFunction n) (x : Fin m → BitString n)
    (a) (ha : a ∈ rows f x) : (encProd encBits encBool a).length = 2 * n + 2 := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  enc_len [List.length_ofFn]

/-- Bound the machine clock in terms of the code length, dimension and sample count. -/
theorem checkTime_le (d r : ℕ) (hr : r ≤ m) (h : List Bool)
    (f : BooleanFunction n) (x : Fin m → BitString n) :
    checkTime d ⟨r, h, rows f x⟩ ≤
      (m + 1) * (4 * h.length + 8 * n + 14 + (h.length + 2 * n + 3) ^ d) := by
  have he := row_length f x
  have hmax : listMax (fun a => (encProd encBits encBool a).length) (rows f x) ≤
      2 * n + 2 := listMax_le fun a ha => (he a ha).le
  have hlen := length_encList_of_forall (encProd encBits encBool) (rows f x) he
  have hx : (rows f x).length = m := List.length_ofFn
  have hp : (encCoefficientBatch (h, rows f x)).length =
      2 * h.length + 1 + m * (2 * (2 * n + 2) + 1) := by
    unfold encCoefficientBatch
    enc_len [hlen, hx]
  have hc : (encCheck ⟨r, h, rows f x⟩).length =
      2 * (encNat r).length + 1 + (encCoefficientBatch (h, rows f x)).length := by
    change (encProd encNat encCoefficientBatch (r, h, rows f x)).length = _
    enc_len
  simp only [checkTime, tallyTime, hc, hp, hx, ← add_assoc, mul_add (m + 1)]
  have := length_encNat_le_self r
  have hm := Nat.mul_le_mul_left (m + 1)
    (Nat.pow_le_pow_left (show h.length + listMax (fun a => (encProd encBits encBool a).length)
      (rows f x) + 1 ≤ h.length + 2 * n + 3 by omega) d)
  nlinarith

/-- The machine score equals the mathematical agreement count. -/
theorem score_rows (h : List Bool) (f g : BooleanFunction n) (x : Fin m → BitString n)
    (he : ∀ y, eval (h, List.ofFn y) = g y) :
    score eval h (rows f x) = agreeCount f g x := by
  simp [score, rows, List.map_ofFn, Function.comp_def, he,
    agreeCount_eq_card]

/-- **Exercise 3.40(a)** [O'Donnell, p. 89][ODonnell2014]. Except with probability
δ, accept a hypothesis of error at most ε/2 and reject one of error above ε. -/
theorem check_failure_le (h : List Bool) (f g : BooleanFunction n)
    (he : ∀ y, eval (h, List.ofFn y) = g y)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hm : 8 / ε ^ 2 * Real.log (2 / δ) ≤ m) :
    (PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
      {x | let yes := check eval ⟨⌈m * (1 - 3 * ε / 4)⌉₊, h, rows f x⟩
           (uniformError f g ≤ ε / 2 ∧ yes = false) ∨ (ε < uniformError f g ∧ yes = true)} ≤
      ENNReal.ofReal δ := by
  refine toOuterMeasure_le_ofReal_of_mul_log one_le_two (by positivity) hδ hm fun _ => ?_
  refine le_trans ?_ ((toOuterMeasure_agreeCount_dev_le (t := m) f g
    (show 0 ≤ ε / 4 by positivity)).trans_eq ?_)
  · apply MeasureTheory.measure_mono
    intro x hx
    simp only [Set.mem_ofPred_eq, check, score_rows h f g x he, decide_eq_false_iff_not,
      decide_eq_true_eq, Nat.ceil_le, not_le] at hx ⊢
    rcases hx with ⟨hg, hy⟩ | ⟨hg, hy⟩
    · exact le_trans (by nlinarith : _ ≤ -((agreeCount f g x : ℝ) - m * (1 - uniformError f g)))
        (neg_le_abs _)
    · exact le_trans (by nlinarith : _ ≤ (agreeCount f g x : ℝ) - m * (1 - uniformError f g))
        (le_abs_self _)
  · congr 3
    field_simp
    ring

end Cslib.MachineLearning.UniformLearning.Validation
