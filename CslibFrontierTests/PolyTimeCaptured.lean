/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Classes.SharpP.Combinators
import CslibFrontier.Computability.Complexity.Classes.Toda.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime

/-!
# Plain captured polynomial-time automation tests

Checks that `fun_prop` (with `maxTransitionDepth := 0`) and `polytime` discharge plain
`Turing.MultiTapeTM.ComputableInPolyTime` goals through `PolyTime.Captured`, including hidden
list-element encoding resolution via `@[program_certificate hlist]` and `binary_mod'` registered in
`certificateExt` for `polytime` without making `HMod.hMod` dispatch in `fun_prop` ambiguous.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PolyTimeCaptured

open Turing.MultiTapeTM

variable {α β : Type} {enc : α ↪ List Bool} {encOut : β ↪ List Bool}

-- `bool_and'` and `bool_or'` discharge captured Boolean conjunctions and disjunctions in both
-- `fun_prop` and `polytime`.
example (p q r : α → Bool)
    (hp : ComputableInPolyTime p enc encBool)
    (hq : ComputableInPolyTime q enc encBool)
    (hr : ComputableInPolyTime r enc encBool) :
    ComputableInPolyTime (fun a => (p a && q a) || !(r a)) enc encBool := by
  fail_if_success (clear hp; fun_prop (config := { maxTransitionDepth := 0 }))
  fail_if_success (clear hq; fun_prop (config := { maxTransitionDepth := 0 }))
  fail_if_success (clear hr; fun_prop (config := { maxTransitionDepth := 0 }))
  fun_prop (config := { maxTransitionDepth := 0 })

example (p q : α → Bool)
    (hp : ComputableInPolyTime p enc encBool)
    (hq : ComputableInPolyTime q enc encBool) :
    ComputableInPolyTime (fun a => !(p a) && (q a || p a)) enc encBool := by
  fail_if_success (clear hp; polytime)
  fail_if_success (clear hq; polytime)
  polytime

-- `bitsHeadDWithInput` resolves `encBits` and `encBool` without `ListEncoding` synthesis,
-- including inside Boolean `if` guards with unconstrained `?encC`.
example (w : α → List Bool) (d : α → Bool)
    (hw : ComputableInPolyTime w enc encBits)
    (hd : ComputableInPolyTime d enc encBool) :
    ComputableInPolyTime (fun a => (w a).headD (d a)) enc encBool := by
  fail_if_success (clear hw; fun_prop (config := { maxTransitionDepth := 0 }))
  fail_if_success (clear hd; fun_prop (config := { maxTransitionDepth := 0 }))
  fun_prop (config := { maxTransitionDepth := 0 })

example (w t e : α → List Bool)
    (hw : ComputableInPolyTime w enc encBits)
    (ht : ComputableInPolyTime t enc encBits)
    (he : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun a => if (w a).headD false then t a else e a) enc encBits := by
  fail_if_success (clear hw; polytime)
  polytime

-- `cond'` works in both `fun_prop` and `polytime`, with arbitrary Boolean guard encoding.
example {encC : Bool ↪ List Bool} (c : α → Bool) (t e : α → β)
    (hc : ComputableInPolyTime c enc encC)
    (ht : ComputableInPolyTime t enc encOut)
    (he : ComputableInPolyTime e enc encOut) :
    ComputableInPolyTime (fun a => _root_.cond (c a) (t a) (e a)) enc encOut := by
  fail_if_success (clear hc; fun_prop (config := { maxTransitionDepth := 0 }))
  fun_prop (config := { maxTransitionDepth := 0 })

example (c : α → Bool) (t e : α → List Bool)
    (hc : ComputableInPolyTime c enc encBool)
    (ht : ComputableInPolyTime t enc encBits)
    (he : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun a => _root_.cond (!(c a)) (t a) (e a)) enc encBits := by
  polytime

-- `listHeadDWithInput` handles computed fallbacks, constant fallbacks, and outer projections.
example (f : α → List β) (d : α → β)
    (hf : ComputableInPolyTime f enc (encList encOut))
    (hd : ComputableInPolyTime d enc encOut) :
    ComputableInPolyTime (fun a => (f a).headD (d a)) enc encOut := by
  fail_if_success (clear hf; fun_prop (config := { maxTransitionDepth := 0 }))
  fail_if_success (clear hd; fun_prop (config := { maxTransitionDepth := 0 }))
  fun_prop (config := { maxTransitionDepth := 0 })

example (f : α → List (List Bool × ℕ)) (d : α → List Bool × ℕ)
    (hf : ComputableInPolyTime f enc (encList (encProd encBits encNat)))
    (hd : ComputableInPolyTime d enc (encProd encBits encNat)) :
    ComputableInPolyTime (fun a => ((f a).headD (d a)).1) enc encBits := by
  polytime

example (f : α → List (List Bool))
    (hf : ComputableInPolyTime f enc (encList encBits)) :
    ComputableInPolyTime (fun a => (f a).headD []) enc encBits := by
  polytime

example (f : α → List (List Bool × ℕ))
    (hf : ComputableInPolyTime f enc (encList (encProd encBits encNat))) :
    ComputableInPolyTime (fun a => (f a).head?.isSome) enc encBool := by
  fun_prop (config := { maxTransitionDepth := 0 })

-- `listTakeWithInput` and `listDropWithInput` check the unary count premise.
example (f : α → List β) (k : α → ℕ)
    (hf : ComputableInPolyTime f enc (encList encOut))
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => ((f a).take (k a)).drop 1) enc (encList encOut) := by
  fail_if_success (clear hk; fun_prop (config := { maxTransitionDepth := 0 }))
  fun_prop (config := { maxTransitionDepth := 0 })

example (f : α → List β) (k : α → ℕ)
    (hf : ComputableInPolyTime f enc (encList encOut))
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => ((f a).drop (k a)).take (k a)) enc (encList encOut) := by
  polytime

-- `countWithInput` resolves the hidden element encoding `encNat` (absent from output `encUnary`)
-- via `@[program_certificate hlist]` in `polytime`, and via `hlist`-first order in `fun_prop`.
example (f : α → List ℕ) (x : α → ℕ)
    (hf : ComputableInPolyTime f enc (encList encNat))
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => (f a).count (x a)) enc encUnary := by
  fail_if_success (clear hf; polytime)
  fail_if_success (clear hx; polytime)
  polytime

example (f : α → List (ℕ × List Bool))
    (hf : ComputableInPolyTime f enc (encList (encProd encNat encBits))) :
    ComputableInPolyTime (fun a => (f a).count (0, [])) enc encUnary := by
  polytime

example (f : α → List ℕ) (x : α → ℕ)
    (hf : ComputableInPolyTime f enc (encList encNat))
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => (f a).count (x a)) enc encUnary := by
  fun_prop (config := { maxTransitionDepth := 0 })

-- `anyConst` scans a fixed list whose index type carries no encoding.
private structure UnencodedTag where
  label : ℕ → ℕ

example (tags : List UnencodedTag) (test : α → UnencodedTag → Bool)
    (htest : ∀ t ∈ tags, ComputableInPolyTime (fun a => test a t) enc encBool) :
    ComputableInPolyTime (fun a => tags.any (test a)) enc encBool := by
  fun_prop (config := { maxTransitionDepth := 0 })

example (tags : List UnencodedTag) (test : α → UnencodedTag → Bool)
    (htest : ∀ t ∈ tags, ComputableInPolyTime (fun a => test a t) enc encBool) :
    ComputableInPolyTime (fun a => tags.any (test a)) enc encBool := by
  polytime

-- `binary_mod'` is registered in `certificateExt` for `polytime` without `@[fun_prop]`, so
-- `polytime` closes binary `%` (together with `binary_add'` / `binary_sub'`) while `fun_prop`
-- remains unambiguous on `encUnary`.
example (x y : α → ℕ)
    (hx : ComputableInPolyTime x enc encNat)
    (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun a => x a % y a) enc encNat := by
  fail_if_success fun_prop (config := { maxTransitionDepth := 0 })
  polytime

example (x y z : α → ℕ)
    (hx : ComputableInPolyTime x enc encNat)
    (hy : ComputableInPolyTime y enc encNat)
    (hz : ComputableInPolyTime z enc encNat) :
    ComputableInPolyTime (fun a => (x a + y a - z a % y a) % y a) enc encNat := by
  polytime

example (x : α → ℕ) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a => x a % 2) enc encUnary := by
  polytime

-- `unary_min`, `unary_max`, and `unary_max'` discharge plain unary min/max goals without
-- `.of_tidy` transitions, and `unary_min'` is available explicitly alongside `binary_min_unary'`.
example (x y : α → ℕ)
    (hx : ComputableInPolyTime x enc encUnary)
    (hy : ComputableInPolyTime y enc encUnary) :
    ComputableInPolyTime (fun a => max (x a) (y a)) enc encUnary := by
  fail_if_success (clear hx; fun_prop (config := { maxTransitionDepth := 0 }))
  fail_if_success (clear hy; fun_prop (config := { maxTransitionDepth := 0 }))
  fun_prop (config := { maxTransitionDepth := 0 })

example (x y : α → ℕ)
    (hx : ComputableInPolyTime x enc encUnary)
    (hy : ComputableInPolyTime y enc encUnary) :
    ComputableInPolyTime (fun a => min (max (x a) 1) (y a)) enc encUnary :=
  ComputableInPolyTime.unary_min' (by polytime) hy

end CslibFrontierTests.PolyTimeCaptured

namespace CslibFrontierTests.PolyTimeBinaryWord

open Turing.MultiTapeTM

example : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / p.2)
    (encProd encUnary encUnary) encUnary := by fun_prop

example : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 % p.2)
    (encProd encUnary encUnary) encUnary := by fun_prop

example : ComputableInPolyTime (fun word : List Bool => word) (encList encBool) encBits := by
  fun_prop

example {α : Type} {input : α ↪ List Bool} {width row : α → ℕ} {word : α → List Bool}
    (hwidth : ComputableInPolyTime width input encUnary)
    (hrow : ComputableInPolyTime row input encUnary)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => Cslib.BitString.listRow (width a) (row a) (word a))
      input encBits := by
  fail_if_success (clear hword; fun_prop)
  fun_prop

example : Cslib.BitString.listRow 0 7 [true] = [] := by decide
example : Cslib.BitString.listRow 3 0 [true] = [true, false, false] := by decide

-- The complete framed source is reused by both a raw-word operation and its unary count.
example : ComputableInPolyTime
    (fun votes : List Bool => Cslib.BitString.listNonpositiveMargin votes
      (Cslib.BitString.listStrictMajority votes)) (encList encBool) encBool := by
  fun_prop

example {α : Type} {input : α ↪ List Bool} {votes : α → List Bool}
    (hvotes : ComputableInPolyTime votes input encBits) :
    ComputableInPolyTime (fun a => (votes a).count true) input encUnary := by
  fun_prop

-- A fixed Boolean operation needs no separate computational assumption.
example (op : Bool → Bool → Bool) :
    ComputableInPolyTime (fun p : List Bool × List Bool => p.1.zipWith op p.2)
      (encProd encBits encBits) encBits := by
  fun_prop

end CslibFrontierTests.PolyTimeBinaryWord

namespace CslibFrontierTests.PolyTimeEncodedProjection

open Turing.MultiTapeTM

example {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {input : γ ↪ List Bool} {output : α ↪ List Bool} {f : γ → α × β}
    (hf : ComputableInPolyTime f input (encProd encA encB))
    (h : ComputableInPolyTime (fun a => a) encA output) :
    ComputableInPolyTime (fun x => (f x).1) input output := by
  fail_if_success (clear h; fun_prop)
  exact hf.fstWithEncoding h

example {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {input : γ ↪ List Bool} {output : β ↪ List Bool} {f : γ → α × β}
    (hf : ComputableInPolyTime f input (encProd encA encB))
    (h : ComputableInPolyTime (fun a => a) encB output) :
    ComputableInPolyTime (fun x => (f x).2) input output := by
  fail_if_success (clear hf; fun_prop)
  exact hf.sndWithEncoding h

-- The conversion is an ordinary supplied certificate; no change of the input encoding is hidden.
example : ComputableInPolyTime
    (fun p : List Bool × ℕ => p.1.take (p.2 + 1))
    (encProd (encList encBool) encUnary) encBits := by
  have hconvert : ComputableInPolyTime (fun l => l) (encList encBool) encBits :=
    ComputableInPolyTime.listToBits
  fun_prop

example : ComputableInPolyTime
    (fun p : ℕ × List Bool => p.2.take (p.1 + 1))
    (encProd encUnary (encList encBool)) encBits := by
  have hconvert : ComputableInPolyTime (fun l => l) (encList encBool) encBits :=
    ComputableInPolyTime.listToBits
  fun_prop

end CslibFrontierTests.PolyTimeEncodedProjection

namespace CslibFrontierTests.PolyTimeMetadata

open Turing.MultiTapeTM

private def reverseCopy (word : List Bool) : List Bool := word.reverse ++ word

@[program_certificate]
private theorem reverseCopy_polytime : ComputableInPolyTime reverseCopy encBits encBits := by
  unfold reverseCopy
  fun_prop

attribute [irreducible] reverseCopy

-- `fun_prop` and `polytime` ignore `no_index` goal metadata and local `let` bindings across plain
-- goals, including user `@[program_certificate]` theorems.
example {α : Type} (encoding : α ↪ List Bool) :
    no_index (ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => Cslib.BitString.listXor (p.1 + 1) p.2)
      (encProd encUnary (encList encBits)) encBits) ∧
    no_index (ComputableInPolyTime
      (fun p : ℕ × List (List Bool) =>
        let initial := (p.1 + 1, p.2)
        Cslib.BitString.listXor initial.1 initial.2)
      (encProd encUnary (encList encBits)) encBits) ∧
    no_index (ComputableInPolyTime
      (fun word : List Bool => let copied := word.tail; copied.reverse) encBits encBits) ∧
    no_index (ComputableInPolyTime
      (fun values : List α => let copied := values.tail; copied.reverse)
      (encList encoding) (encList encoding)) ∧
    no_index (ComputableInPolyTime
      (fun word : List Bool => let copied := word.tail; reverseCopy copied) encBits encBits) :=
  ⟨by fun_prop, by polytime, by polytime, by fun_prop, by polytime⟩

example : no_index (ComputableInPolyTime
    (fun word : List Bool => let copied := word.tail; copied.reverse) encBits encBits) := by
  fun_prop

example : no_index (ComputableInPolyTime
    (fun word : List Bool => let copied := word.tail; reverseCopy copied) encBits encBits) := by
  fun_prop

example {α : Type} (encoding : α ↪ List Bool)
    (algBits : List Bool → List Bool) (hBits : ComputableInPolyTime algBits encBits encBits)
    (algList : List α → List α)
    (hList : ComputableInPolyTime algList (encList encoding) (encList encoding)) :
    no_index (ComputableInPolyTime
      (fun word : List Bool => let copied := word.tail; (algBits copied).reverse)
      encBits encBits) ∧
    no_index (ComputableInPolyTime
      (fun values : List α => let copied := values.tail; (algList copied).reverse)
      (encList encoding) (encList encoding)) := by
  refine ⟨?_, ?_⟩
  · clear hList
    fail_if_success (clear hBits; fun_prop)
    fail_if_success (clear hBits; polytime)
    fun_prop
  · clear hBits
    fail_if_success (clear hList; fun_prop)
    fail_if_success (clear hList; polytime)
    polytime

end CslibFrontierTests.PolyTimeMetadata

namespace CslibFrontierTests.PolyTimeMixes

open Cslib Cslib.Complexity Turing.MultiTapeTM
variable {α : Type} {enc : α ↪ List Bool}

/-- The WPP singleton target requires the integer routine certificate. -/
example {f : α → ℤ} (hf : ComputableInPolyTime f enc encIntBin) :
    ComputableInPolyTime (fun a => [f a]) enc (encList encIntBin) := by
  fail_if_success (clear hf; fun_prop (config := { maxSteps := 8 }))
  fun_prop

/-- `polytime` prepares plain hypotheses, verifier combinators (`andVerifier`, `orVerifier`,
`selectVerifier`), the SBP threshold, and Toda's `sharpTest` without manual conversions. -/
example {f : α → ℤ} (hf : ComputableInPolyTime f enc encIntBin)
    {k : α → ℕ} {V W W' : α × List Bool → Bool}
    (hk : ComputableInPolyTime k enc encUnary)
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    (hW : ComputableInPolyTime W (encProd enc encBits) encBool)
    (hW' : ComputableInPolyTime W' (encProd enc encBits) encBool)
    {kNat : α → ℕ} (hkNat : ComputableInPolyTime kNat enc encNat) (q : Polynomial ℕ)
    {VToda : (α × List Bool) × List Bool → Bool}
    (hVToda : ComputableInPolyTime VToda (encProd (encProd enc encBits) encBits) encBool)
    (R Z : Polynomial ℕ) :
    ComputableInPolyTime (fun a => [f a]) enc (encList encIntBin) ∧
    ComputableInPolyTime (andVerifier k V W) (encProd enc encBits) encBool ∧
    ComputableInPolyTime (orVerifier k V W) (encProd enc encBits) encBool ∧
    ComputableInPolyTime (selectVerifier V W) (encProd enc encBits) encBool ∧
    ComputableInPolyTime (selectVerifier V W') (encProd enc encBits) encBool ∧
    ComputableInPolyTime (fun a => 3 * (kNat a * 2 ^ q.eval (enc a).length)) enc encNat ∧
    ComputableInPolyTime (fun x : α × List Bool =>
      Toda.sharpTest (fun r z => VToda ((x.1, r), z)) (R.eval (enc x.1).length)
        (Z.eval (enc x.1).length) x.2) (encProd enc encBits) encBool :=
  ⟨by polytime, by fun_prop, by fun_prop, by fun_prop, by fun_prop, by polytime, by polytime⟩

end CslibFrontierTests.PolyTimeMixes

namespace CslibFrontierTests.PolyTimeScans

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev rawInput := encProd encBits encBool
private abbrev framedInput := encProd (encList encBool) encBool

/-- Framed-list and raw-bit scan automation (`count`, `any`, `all`) and concrete evaluations on
nonempty and empty words. -/
example :
    (ComputableInPolyTime (fun p : List Bool × Bool => p.1.count p.2) framedInput encUnary ∧
      ComputableInPolyTime (fun p : List Bool × Bool => p.1.any fun b => b == p.2)
        framedInput encBool ∧
      ComputableInPolyTime (fun p : List Bool × Bool => p.1.all fun b => b == p.2)
        framedInput encBool ∧
      ComputableInPolyTime (fun p : List Bool × Bool => p.1.count p.2) rawInput encUnary ∧
      ComputableInPolyTime (fun p : List Bool × Bool => p.1.any fun b => b == p.2)
        rawInput encBool ∧
      ComputableInPolyTime (fun p : List Bool × Bool => p.1.all fun b => b == p.2)
        rawInput encBool) ∧
    ([false, true, false, true, true].countP (· == true) = 3 ∧
      [false, true].any (· == true) = true ∧
      [false, true].all (· == true) = false ∧
      ([] : List Bool).countP (· == true) = 0 ∧
      ([] : List Bool).any (· == true) = false ∧
      ([] : List Bool).all (· == true) = true) :=
  ⟨⟨by polytime, by polytime, by polytime, by polytime, by polytime, by polytime⟩,
   by decide⟩

end CslibFrontierTests.PolyTimeScans

namespace CslibFrontierTests.PolyTimeSearch

open Turing.MultiTapeTM

-- The bound and the joint predicate certificate are independently necessary.
example {α : Type} (input : α ↪ List Bool) (bound : α → ℕ)
    (predicate : α → ℕ → Prop) [∀ a, DecidablePred (predicate a)]
    (hbound : ComputableInPolyTime bound input encUnary)
    (hpredicate : ComputableInPolyTime (fun p : α × ℕ => decide (predicate p.1 p.2))
      (encProd input encUnary) encBool) :
    ComputableInPolyTime (fun a => Nat.findGreatest (predicate a) (bound a))
      input encUnary ∧
    ComputableInPolyTime (fun a => Nat.findGreatest (predicate a) (bound a))
      input encUnary := by
  constructor
  · fail_if_success (clear hbound; fun_prop)
    fail_if_success (clear hpredicate; fun_prop)
    fun_prop
  · fail_if_success (clear hbound; polytime)
    fail_if_success (clear hpredicate; polytime)
    polytime

-- Framed and raw bit lists and arithmetic predicates with a computed unary bound.
example :
    ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        Nat.findGreatest (fun i => (p.1[i]?).getD false = true) (p.2 + p.1.length))
      (encProd encBits encUnary) encUnary ∧
    ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        Nat.findGreatest (fun i => (p.1[i]?).getD false = true) (p.2 + p.1.length))
      (encProd (encList encBool) encUnary) encUnary ∧
    ComputableInPolyTime
      (fun n : ℕ => Nat.findGreatest (fun i => i * i ≤ n) (n + 1))
      encUnary encUnary :=
  ⟨by fun_prop, by polytime, by polytime⟩

example :
    Nat.findGreatest (fun _ => False) 0 = 0 ∧
    Nat.findGreatest (fun _ => True) 0 = 0 ∧
    Nat.findGreatest (fun _ => False) 8 = 0 ∧
    Nat.findGreatest (fun i => i = 0) 8 = 0 ∧
    Nat.findGreatest (fun i => i = 9) 8 = 0 ∧
    Nat.findGreatest (fun i => i = 8) 8 = 8 ∧
    Nat.findGreatest (fun i => i = 2 ∨ i = 5 ∨ i = 9) 8 = 5 ∧
    Nat.findGreatest (fun i => ([false, true, false, true][i]?).getD false = true) 6 = 3 ∧
    Nat.findGreatest (fun i => i * i ≤ 24) 25 = 4 := by decide

end CslibFrontierTests.PolyTimeSearch

namespace CslibFrontierTests.PolyTimeSum

open Turing.MultiTapeTM

-- Equal empty payloads remain distinct because the tag is always present.
private def emptyUnit : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩

example {α β Input : Type} (left : α ↪ List Bool) (right : β ↪ List Bool)
    (input : Input ↪ List Bool) (f : Input → α) (g : Input → β)
    (hf : ComputableInPolyTime f input left) (hg : ComputableInPolyTime g input right)
    (empty : Empty ↪ List Bool) :
    encSum emptyUnit emptyUnit (.inl ()) = [false] ∧
    encSum emptyUnit emptyUnit (.inr ()) = [true] ∧
    (encSum encUnary encBits (.inr [false, true])).length = 3 ∧
    ComputableInPolyTime (fun x => Sum.inl (f x)) input (encSum left right) ∧
    ComputableInPolyTime (fun x => let value := g x; Sum.inr value) input (encSum left right) ∧
    ComputableInPolyTime (Sum.inr : ℕ → Empty ⊕ ℕ) encUnary (encSum empty encUnary) ∧
    ComputableInPolyTime (Sum.inl : ℕ → ℕ ⊕ Empty) encUnary (encSum encUnary empty) := by
  refine ⟨rfl, rfl, rfl, ?_, by fun_prop, by fun_prop, by fun_prop⟩
  fail_if_success (clear hf; fun_prop)
  fun_prop

example : ComputableInPolyTime
    (fun s : ℕ ⊕ (ℕ × Bool) => (s.getLeft?, s.getRight?))
    (encSum encNat (encProd encUnary encBool))
    (encProd (encSilentOption encNat) (encSilentOption (encProd encUnary encBool))) := by
  fun_prop

example : ComputableInPolyTime
    (Sum.elim (fun n : ℕ => n + 1) (fun b : Bool => if b then 2 else 0))
    (encSum encNat encBool) encNat := by
  fun_prop

example : ComputableInPolyTime
    (fun p : ℕ × (ℕ ⊕ (Bool ⊕ ℕ)) =>
      p.2.elim (fun n => p.1 + n)
        (fun rest => rest.elim (fun b => if b then p.1 else 0) (fun m => p.1 * m)))
    (encProd encNat (encSum encNat (encSum encBool encNat))) encNat := by
  fun_prop

-- Negative guard: `sumElimWithInput` must not conflate `encNat` and `encUnary` summand encodings.
example (f : ℕ → ℕ) (hf : ComputableInPolyTime f encUnary encNat) :
    ComputableInPolyTime (Sum.elim f id) (encSum encUnary encNat) encNat := by
  fail_if_success
    have : ComputableInPolyTime (Sum.elim f id) (encSum encNat encNat) encNat := by fun_prop
  fun_prop

-- Nested `Sum.elim` with local branch certificates and conditionals closes under `polytime`.
example (h : ℕ × Bool → ℕ) (hh : ComputableInPolyTime h (encProd encUnary encBool) encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × (ℕ ⊕ (Bool ⊕ ℕ)) =>
        p.2.elim (fun n => if n == 0 then p.1 else n)
          (fun rest => rest.elim (fun b => h (p.1, b)) (fun m => p.1 + m)))
      (encProd encUnary (encSum encUnary (encSum encBool encUnary))) encUnary := by
  polytime

end CslibFrontierTests.PolyTimeSum
