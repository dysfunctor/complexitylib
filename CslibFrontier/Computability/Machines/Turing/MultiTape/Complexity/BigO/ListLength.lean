/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.UnaryDivision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives

/-!
# Linear bounds for the length of an encoded list

A two-state finite transducer (`Turing.MultiTapeTM.ComputableInOWithOutput.frameCountT`) counts
framed
entries of an `encList`-encoded word in one pass (`frameCountT_run_encList`), computing
`List.length` in unary within linear time and space
(`Turing.MultiTapeTM.ComputableInOWithOutput.listLengthUnary`) and in logarithmic space
(`Turing.MultiTapeTM.ComputableInLogSpace.listLength`).

## Main definitions

* `Turing.MultiTapeTM.ComputableInOWithOutput.frameCountT`: two-state transducer counting framed
  entries of
  an `encList`-encoded word in unary.

## Main results

* `Turing.MultiTapeTM.ComputableInOWithOutput.frameCountT_run_frame`: single-frame stepping equation
  for
  `frameCountT`.
* `Turing.MultiTapeTM.ComputableInOWithOutput.listLengthUnary`: linear time and charged space for
  `List.length` from `encList enc` to `encUnary`.
* `Turing.MultiTapeTM.ComputableInOWithOutput.listLengthBin`: linear time and charged space for
  `List.length` from `encList enc` to `encNat`.
* `Turing.MultiTapeTM.ComputableInOWithOutput.bitsLengthDivConst`: linear time and charged space for
  dividing the bit-length of a raw bitstring by a positive constant `k` (`encBits` to `encUnary`).
-/

public section

namespace Turing.MultiTapeTM.ComputableInOWithOutput

/-- Transducer counting framed entries of an `encList` word (outputting `encUnary l.length`). -/
@[expose]
def frameCountT : Transducer Bool Bool where
  q₀ := false
  step
    | false, true => (true, [])
    | false, false => (false, [true])
    | true, _ => (false, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

/-- Running `frameCountT` across a single delimited word emits `true` before continuing on
`rest`. -/
theorem frameCountT_run_frame (w rest : List Bool) :
    frameCountT.run false (delimit w ++ rest) = true :: frameCountT.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [delimit_cons, List.cons_append, Transducer.run_cons, frameCountT, List.nil_append]
    exact ih

/-- Running `frameCountT` on an `encList`-encoded word produces its length in unary. -/
theorem frameCountT_run_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    frameCountT.run frameCountT.q₀ (encList enc l) = encUnary l.length := by
  change frameCountT.run false (encList enc l) = encUnary l.length
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [encList_cons, frameCountT_run_frame, ih, List.length_cons,
      encUnary_apply, encUnary_apply, List.replicate_succ]

/-- The length of an encoded list in unary, within linear time and space, by counting framed
entries with a two-state transducer. -/
theorem listLengthUnary {α : Type} (enc : α ↪ List Bool) :
    ComputableInOWithOutput (List.length (α := α)) (encList enc) encUnary
      (fun l => (encList enc l).length) (fun l => (encList enc l).length) :=
  (ComputableInDegree.of_transducer frameCountT fun l =>
    (frameCountT_run_encList enc l).symm).inO_one

/-- Computing `List.length` in binary (`encNat`) runs in linear time and space `O(|encList enc l|)`,
composing `listLengthUnary` with `unaryToNat`. -/
theorem listLengthBin {α : Type} (enc : α ↪ List Bool) :
    ComputableInOWithOutput (List.length (α := α)) (encList enc) encNat
      (fun l => (encList enc l).length) (fun l => (encList enc l).length) :=
  (unaryToNat.comp (listLengthUnary enc)).mono 2
    (fun l => by have := length_le_length_encList enc l; omega)
    (fun l => by have := length_le_length_encList enc l; omega)

/-- Dividing a bitstring's length by a positive constant `k` (`encBits → encUnary`) runs in linear
time and space, composing `lengthUnary` with `computableInO_unary_div_const`. -/
theorem bitsLengthDivConst {k : ℕ} (hk : 0 < k) :
    ComputableInOWithOutput (fun w : List Bool => w.length / k) encBits encUnary
      (fun w => w.length) (fun w => w.length) :=
  ((computableInO_unary_div_const hk).comp lengthUnary).mono 2
    (fun _ => by omega) (fun _ => by omega)

end Turing.MultiTapeTM.ComputableInOWithOutput
