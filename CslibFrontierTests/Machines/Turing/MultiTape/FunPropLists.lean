/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests of local-only files)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists

/-!
# Assembling programs with `fun_prop`

Programs stated directly, assembled by `fun_prop`, with their bounds checked once. The zero test
stays linear on a decidable condition, so an `if` on `n = 0` with linear branches stays linear in
both time and space.
-/

namespace CslibFrontierTests.FunPropLists

open Turing.MultiTapeTM

/-- A list operation with a test on the list, by the `isEmpty'` and `headD'` rules. -/
example : ComputableInOWithOutput (fun l : List ℕ => if l.isEmpty then [] else l.headD 0 :: l.tail)
    (encList encNat) (encList encNat) (fun l => (encList encNat l).length)
    fun l => (encList encNat l).length := by
  refine .mono (by fun_prop) 16 (fun l => ?_) fun l => ?_ <;>
  · cases l with
    | nil => simp
    | cons a l =>
      simp only [encList_cons, List.length_append, length_delimit, List.isEmpty_cons,
        List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte, length_encProd]
      omega

/-- Connectives and a test against a constant of a finite type, within the bounds of the pair. -/
example : ComputableInOWithOutput (fun p : Bool × Bool => !(p.1 && decide (p.2 = true)) || p.2)
    (encProd encBool encBool) encBool (fun p => (encProd encBool encBool p).length)
    fun p => (encProd encBool encBool p).length :=
  .mono (by fun_prop) 8 (fun _ => by omega) fun _ => by omega

/-- `iteDecide` with `natIsZero'`: the test on `n = 0` costs no more than reading `n`, so an `if`
with linear branches stays linear in both time and space. -/
example : ComputableInOWithOutput (fun n => if n = 0 then 1 else n) encNat encNat
    (fun n => (encNat n).length) fun n => (encNat n).length := by
  refine .mono (by fun_prop) 2 (fun n => ?_) fun n => ?_ <;>
  · split_ifs <;> omega

/-- With `natPred` in the `else` branch, its registered quadratic time bound dominates while
charged space stays linear. -/
example : ComputableInOWithOutput (fun n => if n = 0 then 1 else n - 1) encNat encNat
    (fun n => ((encNat n).length + 1) ^ 2) fun n => (encNat n).length + 1 := by
  refine .mono (by fun_prop) 8 (fun n => ?_) fun n => ?_ <;>
  · split_ifs <;> nlinarith

/-- `optionIsNone` and `optionGetD` on a computed option. -/
example : ComputableInOWithOutput (fun o : Option Bool => o.isNone || o.getD true)
    (encSilentOption encBool) encBool (fun o => (encSilentOption encBool o).length)
    fun o => (encSilentOption encBool o).length :=
  .mono (by fun_prop) 4 (fun _ => by omega) fun _ => by omega

/-- `optionToList'` and `listAppend'` compose without `Inhabited` on the payload type and preserve
the producer bounds up to a constant factor. -/
example : ComputableInOWithOutput (fun p : List Empty × Option Empty => p.1 ++ p.2.toList)
    (encProd (encList ⟨Empty.elim, fun e => nomatch e⟩)
      (encSilentOption ⟨Empty.elim, fun e => nomatch e⟩))
    (encList ⟨Empty.elim, fun e => nomatch e⟩)
    (fun p => (encProd (encList ⟨Empty.elim, fun e => nomatch e⟩)
      (encSilentOption ⟨Empty.elim, fun e => nomatch e⟩) p).length)
    fun p => (encProd (encList ⟨Empty.elim, fun e => nomatch e⟩)
      (encSilentOption ⟨Empty.elim, fun e => nomatch e⟩) p).length :=
  .mono (by fun_prop) 2 (fun _ => by omega) fun _ => by omega

/-- `delimit'`, `undelimit'`, `dropDelimited'`, `bitsAppend'` and `bitsLengthUnary'` assemble
bit-string and unary-length pipelines within linear bounds. -/
example : ComputableInOWithOutput
    (fun p : List Bool × List Bool =>
      (delimit (undelimit p.1) ++ dropDelimited p.2, (undelimit p.1).length))
    (encProd encBits encBits) (encProd encBits encUnary)
    (fun p => (encProd encBits encBits p).length)
    fun p => (encProd encBits encBits p).length :=
  .mono (by fun_prop) 3 (fun _ => by omega) fun _ => by omega

/-- Boundary check: `bitsLengthUnary'` produces `encUnary`, not `encNat`, both directly and after
`bitsAppend'`, and `bitsAppend'` produces `encBits`, not `encList encBool`. -/
example : True := by
  fail_if_success
    have _ : ∃ T S, ComputableInOWithOutput (fun w : List Bool => w.length) encBits encNat T S :=
      ⟨_, _, by fun_prop⟩
  fail_if_success
    have _ : ∃ T S, ComputableInOWithOutput (fun p : List Bool × List Bool => (p.1 ++ p.2).length)
        (encProd encBits encBits) encNat T S :=
      ⟨_, _, by fun_prop⟩
  fail_if_success
    have _ : ∃ T S, ComputableInOWithOutput (fun p : List Bool × List Bool => p.1 ++ p.2)
        (encProd encBits encBits) (encList encBool) T S :=
      ⟨_, _, by fun_prop⟩
  trivial

end CslibFrontierTests.FunPropLists
