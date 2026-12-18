/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeComposition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives

/-! # Direct plain `ComputableInPolyTime` primitives, automation and negative boundaries -/

open Turing.MultiTapeTM

/-! ## Core projections, Booleans and framing -/

namespace CslibFrontierTests.Internal.PlainCore

example :
    ComputableInPolyTime (fun b : Bool => (b, !b)) encBool (encProd encBool encBool) ∧
    ComputableInPolyTime (fun b : Bool => if b then !b else b) encBool encBool :=
  ⟨by fun_prop, by fun_prop⟩

example {α β : Type} {input : α ↪ List Bool} {word _unknown : α → List Bool}
    (hword : ComputableInPolyTime word input encBits)
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {left right _right : α → Bool}
    (hl : ComputableInPolyTime left encA encBool)
    (hr : ComputableInPolyTime right encA encBool)
    {pLeft pRight : α → Prop} [∀ a, Decidable (pLeft a)] [∀ a, Decidable (pRight a)]
    (hpl : ComputableInPolyTime (fun a => decide (pLeft a)) encA encBool)
    (hpr : ComputableInPolyTime (fun a => decide (pRight a)) encA encBool)
    {condition _ucond : α → Prop} [∀ a, Decidable (condition a)] [∀ a, Decidable (_ucond a)]
    {yes no : α → β}
    (hc : ComputableInPolyTime (fun a => decide (condition a)) encA encBool)
    (hy : ComputableInPolyTime yes encA encB) (hn : ComputableInPolyTime no encA encB) :
    undelimit ([] : List Bool) = [] ∧
    undelimit [true] = [] ∧
    dropDelimited [true] = [] ∧
    dropDelimited [false, true] = [true] ∧
    ComputableInPolyTime (fun a => (delimit (word a), undelimit (word a), dropDelimited (word a)))
      input (encProd encBits (encProd encBits encBits)) ∧
    ComputableInPolyTime (fun a => left a ^^ right a) encA encBool ∧
    ComputableInPolyTime (fun a => decide (pLeft a ∧ pRight a)) encA encBool ∧
    ComputableInPolyTime (fun a => if condition a then yes a else no a) encA encB := by
  fail_if_success
    have : ComputableInPolyTime (fun a => undelimit (_unknown a)) input encBits := by fun_prop
  fail_if_success
    have : ComputableInPolyTime (fun a => left a ^^ _right a) encA encBool := by fun_prop
  fail_if_success
    have : ComputableInPolyTime (fun a => if _ucond a then yes a else no a) encA encB := by
      fun_prop
  exact ⟨rfl, rfl, rfl, rfl, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

/-! ## Binary arithmetic and unary/binary frontends -/

section LocalAdditionAutomation
attribute [local fun_prop] ComputableInPolyTime.binary_add

example {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hl : ComputableInPolyTime left input encNat)
    (hr : ComputableInPolyTime right input encNat) :
    ComputableInPolyTime (fun a => left a + right a) input encNat ∧
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2) (encProd encNat encNat) encNat := by
  refine ⟨?_, by fun_prop⟩
  fail_if_success (clear hr; fun_prop)
  fail_if_success (clear hl; fun_prop)
  fun_prop

end LocalAdditionAutomation

example {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hl : ComputableInPolyTime left input encNat)
    (hr : ComputableInPolyTime right input encNat) (n : ℕ) :
    ComputableInPolyTime (fun a => decide (left a < right a)) input encBool ∧
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) (encProd encNat encNat) encBool ∧
    ComputableInPolyTime (fun a => left a * right a) input encNat ∧
    ((0 : ℕ).bits.foldl NatMul.mulStep (0, 7)).1 = 0 ∧
    NatMul.mulStep (0, 7) false = (0, 14) ∧
    NatMul.mulStep (0, 7) true = (7, 14) ∧
    (encNat (2 ^ 128)).length = 129 ∧
    NatAdd.addBits false (2 ^ n - 1).bits (1 : ℕ).bits = (2 ^ n).bits ∧
    NatAdd.addBits false [] [] = [] ∧
    NatAdd.addBits false [true] [true] = [false, true] := by
  refine ⟨?_, by fun_prop, ?_, rfl, rfl, rfl,
    by rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_pow], ?_, rfl, rfl⟩
  · fail_if_success (clear hl; fun_prop)
    exact ComputableInPolyTime.binary_lt.comp (hl.prod hr)
  · fail_if_success (clear hr; fun_prop)
    fail_if_success (clear hl; fun_prop)
    exact ComputableInPolyTime.binary_mul' hl hr
  · rw [NatAdd.addBits_bits]
    simp only [Bool.toNat_false, Nat.add_zero]
    congr 1
    have : 0 < 2 ^ n := by positivity
    omega

-- Concrete multiplication certificate evaluated at `(2, 3)`.
example : ∃ c, ComputableInTimeAndSpace (fun p : ℕ × ℕ => p.1 * p.2) (encProd encNat encNat)
      encNat (fun p => c * (((encProd encNat encNat p).length + 1) ^ 3 + 1))
      (fun p => c * ((encProd encNat encNat p).length + 1 + 1)) ∧
    c * (((encProd encNat encNat (2, 3)).length + 1) ^ 3 + 1) = 513 * c ∧
    c * ((encProd encNat encNat (2, 3)).length + 1 + 1) = 9 * c ∧
    encProd encNat encNat (2, 3) = [true, false, true, true, false, true, true] ∧
    encNat (2 * 3) = [false, true, true] ∧
    (encNat (2 * 3)).length ≤ c * ((encProd encNat encNat (2, 3)).length + 1 + 1) := by
  obtain ⟨c, h, hl⟩ := ComputableInOWithOutput.natMul
  have h7 : (encProd encNat encNat (2, 3)).length = 7 := rfl
  exact ⟨c, h, by rw [h7]; ring, by rw [h7]; ring, rfl, rfl, hl (2, 3)⟩

example {α : Type} {input : α ↪ List Bool} {n left right i : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hnNat : ComputableInPolyTime n input encNat)
    (hl : ComputableInPolyTime left input encUnary)
    (hr : ComputableInPolyTime right input encUnary)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a => decide (left a ≤ right a)) input encBool ∧
    ComputableInPolyTime (fun a => decide (left a < right a)) input encBool ∧
    ComputableInPolyTime (fun a => (n a).testBit (i a)) input encBool ∧
    ComputableInPolyTime (fun a => (n a).testBit (i a)) input encBool ∧
    ComputableInPolyTime (fun n : ℕ => n) encUnary encNat := by
  fail_if_success
    have : ComputableInPolyTime (fun n : ℕ => n) encNat encUnary := by fun_prop
  refine ⟨?_, by fun_prop, ?_, ?_, by fun_prop⟩
  · fail_if_success (clear hl; fun_prop)
    fail_if_success (clear hr; fun_prop)
    fun_prop
  · clear hn
    fail_if_success (clear hnNat; fun_prop)
    fail_if_success (clear hi; fun_prop)
    fun_prop
  · clear hnNat
    fail_if_success (clear hn; fun_prop)
    fail_if_success (clear hi; fun_prop)
    fun_prop

/-! ## Option and Pi primitives (including empty types and negative checks) -/

example {α β γ : Type} (enc : α ↪ List Bool) {a : α ↪ List Bool} {b : β ↪ List Bool}
    {c : γ ↪ List Bool} (e : Empty ↪ List Bool)
    {value : α → Option β} (hvalue : ComputableInPolyTime value a (encSilentOption b))
    {valueE : α → Option Empty} (hvalueE : ComputableInPolyTime valueE a (encSilentOption e))
    {fallbackB _ufallbackB : α → β} (hfallbackB : ComputableInPolyTime fallbackB a b)
    {fallbackC : α → γ} (hfallbackC : ComputableInPolyTime fallbackC a c)
    {body _ubody : α → β → γ}
    (hbody : ComputableInPolyTime (fun p : α × β => body p.1 p.2) (encProd a b) c)
    {bodyE : α → Empty → γ}
    (hbodyE : ComputableInPolyTime (fun p : α × Empty => bodyE p.1 p.2) (encProd a e) c) :
    ComputableInPolyTime (some (α := α)) enc (encSilentOption enc) ∧
    ComputableInPolyTime (fun x => (value x).isSome) a encBool ∧
    ComputableInPolyTime (fun p : Option Empty × Empty => p.1.getD p.2)
      (encProd (encSilentOption e) e) e ∧
    ComputableInPolyTime (fun x => (valueE x).isSome) a encBool ∧
    ComputableInPolyTime (fun x => (value x).getD (fallbackB x)) a b ∧
    ComputableInPolyTime (fun x => (value x).elim (fallbackC x) (body x)) a c ∧
    ComputableInPolyTime (fun x => (valueE x).elim (fallbackC x) (bodyE x)) a c ∧
    ComputableInPolyTime (fun x => (value x).map (body x)) a (encSilentOption c) := by
  fail_if_success
    have : ComputableInPolyTime (fun x => (value x).getD (_ufallbackB x)) a b := by fun_prop
  fail_if_success
    have : ComputableInPolyTime (fun x => (value x).elim (fallbackC x) (_ubody x)) a c := by
      fun_prop
  fail_if_success
    have : ComputableInPolyTime (fun x => (value x).map (_ubody x)) a (encSilentOption c) := by
      fun_prop
  exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop,
    by fun_prop, by fun_prop⟩

/-! ## List primitives, lookups, and maps -/

example {α β γ : Type} [DecidableEq α] {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encIn : γ ↪ List Bool} {encL encLUnsized : List α ↪ List Bool}
    [ListEncoding encA encL] [SizedListEncoding encA encL] [ListEncoding encA encLUnsized]
    {l lUnsized : γ → List α} {iBin iUn : γ → ℕ} {f : γ → α → β} (d : α)
    (hl : ComputableInPolyTime l encIn encL)
    (_hlUnsized : ComputableInPolyTime lUnsized encIn encLUnsized)
    (hiBin : ComputableInPolyTime iBin encIn encNat)
    (hiUn : ComputableInPolyTime iUn encIn encUnary)
    (hlist : ComputableInPolyTime l encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encProd encIn encA) encB) :
    ComputableInPolyTime (fun x => (l x).getD (iBin x) d) encIn encA ∧
    ComputableInPolyTime (fun x => (l x).getD (iUn x) d) encIn encA ∧
    ComputableInPolyTime (fun x => (l x)[iUn x]?) encIn (encSilentOption encA) ∧
    ComputableInPolyTime (fun x => (l x).map (f x)) encIn (encList encB) ∧
    ComputableInPolyTime (fun x => (l x).map fun a => (x, a))
      encIn (encList (encProd encIn encA)) := by
  fail_if_success
    have := ComputableInPolyTime.listGetD_binary
      (encA := encA) (encL := encLUnsized) d _hlUnsized hiBin
  refine ⟨?_, ?_, ?_, ?_, by fun_prop⟩
  · fail_if_success exact (ComputableInPolyTime.listGetD d).comp (hl.prod hiBin)
    fail_if_success fun_prop
    exact ComputableInPolyTime.listGetD_binary d hl hiBin
  · fail_if_success exact ComputableInPolyTime.listGetD_binary d hl hiUn
    exact (ComputableInPolyTime.listGetD d).comp (hl.prod hiUn)
  · clear hlist
    fail_if_success (clear hl; fun_prop)
    fail_if_success (clear hiUn; fun_prop)
    fun_prop
  · fail_if_success (clear hlist; fun_prop)
    fail_if_success (clear hf; fun_prop)
    exact @ComputableInPolyTime.mapWithInput α β γ encA encB encIn f l hlist hf

example :
    ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD p.2 false)
      (encProd encBits encNat) encBool ∧
    ComputableInPolyTime (fun l : List ℕ => l.getD (l.getD 0 0) 0) (encList encNat) encNat ∧
    ComputableInPolyTime
      (fun word : List Bool => if word.isEmpty then [] else word.tail.reverse)
      encBits encBits ∧
    ComputableInPolyTime (fun p : ℕ × List ℕ => (p.1 :: p.2).reverse ++ p.2)
      (encProd encUnary (encList encUnary)) (encList encUnary) ∧
    ([true, false] : List Bool).getD (2 ^ 64) true = true ∧
    (encList encUnary (List.range 4)).length = 16 :=
  ⟨ComputableInPolyTime.listGetD_binary (encA := encBool) false
      (ComputableInPolyTime.fst encBits encNat) (ComputableInPolyTime.snd encBits encNat),
    ComputableInPolyTime.listGetD_binary 0 ComputableInPolyTime.id'
      ((ComputableInPolyTime.listGetD 0).comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0))),
    by fun_prop, by fun_prop, by decide, by decide⟩

example {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {head : γ → α} {tail left right : γ → List α} {test : ℕ → ℕ → Bool}
    (hhead : ComputableInPolyTime head encIn encA)
    (htail : ComputableInPolyTime tail encIn (encList encA))
    (hleft : ComputableInPolyTime left encIn (encList encA))
    (hright : ComputableInPolyTime right encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : ℕ × ℕ => test p.1 p.2)
      (encProd encUnary encUnary) encBool)
    (htrim : ComputableInPolyTime (fun word : List Bool => word.dropWhile (!·)) encBits encBits) :
    ComputableInPolyTime (fun x => head x :: tail x) encIn (encList encA) ∧
    ComputableInPolyTime (fun x => (left x).reverse ++ right x) encIn (encList encA) ∧
    ComputableInPolyTime (fun n => (List.range n).all (test n)) encUnary encBool ∧
    ComputableInPolyTime (fun word : List Bool => (word.reverse.dropWhile (!·)).reverse)
      encBits encBits := by
  refine ⟨?_, ?_, by fun_prop, by fun_prop⟩
  · fail_if_success (clear hhead; fun_prop)
    fail_if_success (clear htail; fun_prop)
    fun_prop
  · fail_if_success (clear hleft; fun_prop)
    fail_if_success (clear hright; fun_prop)
    fun_prop

end CslibFrontierTests.Internal.PlainCore
