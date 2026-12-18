/-
Copyright (c) 2026 Samuel Schlesinger, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, OpenAI
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured

/-! `fun_prop` synthesis and negative hypothesis guards for list `zipIdx`, `length`, `set`,
`countP`, and `getD`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.ListZipIdx

open Turing.MultiTapeTM

example (empty : Empty ↪ List Bool) : ComputableInPolyTime
    (fun list : List Empty => list.zipIdx) (encList empty)
    (encList (encProd empty encUnary)) := by fun_prop

example {α Input : Type} (enc : α ↪ List Bool) (input : Input ↪ List Bool)
    (list : Input → List α) (hlist : ComputableInPolyTime list input (encList enc)) :
    ComputableInPolyTime (fun x => let values := list x; values.zipIdx)
      input (encList (encProd enc encUnary)) := by
  fail_if_success (clear hlist; fun_prop)
  fun_prop

-- Framing supplies the length for any element encoding, without an element decoder.
example (empty : Empty ↪ List Bool) :
    ComputableInPolyTime (fun list : List Empty => list.zipIdx.length)
      (encList empty) encUnary := by
  fun_prop

example {α Input : Type} (enc : α ↪ List Bool) (input : Input ↪ List Bool)
    (list : Input → List α) (hlist : ComputableInPolyTime list input (encList enc)) :
    ComputableInPolyTime (fun x => (list x).length) input encUnary := by
  fail_if_success (clear hlist; fun_prop)
  fun_prop

example {α Input : Type} (enc : α ↪ List Bool) (input : Input ↪ List Bool)
    (list : Input → List α) (index : Input → ℕ) (value : Input → α)
    (hlist : ComputableInPolyTime list input (encList enc))
    (hindex : ComputableInPolyTime index input encUnary)
    (hvalue : ComputableInPolyTime value input enc) :
    ComputableInPolyTime (fun x => (list x).set (index x) (value x))
      input (encList enc) := by
  fun_prop

-- Computed `countP` and unary `getD` (framed element encodings and raw bit strings).
example {α γ : Type} {encA : α ↪ List Bool} {input : γ ↪ List Bool}
    {values : γ → List α} {test : γ → α → Bool}
    (hl : ComputableInPolyTime values input (encList encA))
    (ht : ComputableInPolyTime (fun p : γ × α => test p.1 p.2)
      (encProd input encA) encBool) :
    ComputableInPolyTime (fun x => (values x).countP (test x)) input encUnary := by
  fail_if_success (clear ht; fun_prop)
  fun_prop

example {α γ : Type} {encA : α ↪ List Bool} {input : γ ↪ List Bool}
    {values : γ → List α} {index : γ → ℕ} (fallback : α)
    (hl : ComputableInPolyTime values input (encList encA))
    (hi : ComputableInPolyTime index input encUnary) :
    ComputableInPolyTime (fun x => (values x).getD (index x) fallback) input encA := by
  fail_if_success (clear hi; fun_prop)
  fun_prop

example {γ : Type} {input : γ ↪ List Bool}
    {word : γ → List Bool} {index : γ → ℕ} (fallback : Bool)
    (hw : ComputableInPolyTime word input encBits)
    (hi : ComputableInPolyTime index input encUnary) :
    ComputableInPolyTime (fun x => (word x).getD (index x) fallback) input encBool := by
  fail_if_success (clear hi; fun_prop)
  fun_prop


-- Membership hypothesis in `idxOf_map_injOn`: outside the list, first-occurrence indices differ.
private def renameIdx (n : ℕ) : ℕ := if n = 7 then 11 else 10

example : (([2, 7, 2] : List ℕ).map renameIdx).idxOf (renameIdx 0) ≠
    ([2, 7, 2] : List ℕ).idxOf 0 ∧ renameIdx 0 = renameIdx 2 := by
  decide

end CslibFrontierTests.ListZipIdx
