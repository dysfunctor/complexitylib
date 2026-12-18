/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Complexity.Classes.Toda.Counting
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Tactic.PPT
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
meta import Lean

/-! Direct clients of the ordinary plain deterministic, degree, space, and PPT rules,
including `maxTransitionDepth := 0` guards, `fail_if_success` checks, retired-tidy
provider absence checks, concrete list/encoding checks, and `iterateWhile` boundary witnesses. -/

set_option linter.privateModule false

namespace CslibFrontierTests.PlainAutomationSupport

open Turing.MultiTapeTM

-- Membership and captured filtering work as written, rather than through a rewritten scan.
example : ComputableInPolyTime
    (fun p : List ℕ × List ℕ => p.1.filter fun x => decide (x ∉ p.2))
    (encProd (encList encNat) (encList encNat)) (encList encNat) := by
  simp only [decide_not]
  fun_prop (config := { maxTransitionDepth := 0 })

example : ComputableInPolyTime
    (fun G : List ℕ × List (ℕ × ℕ) => G.1.flatMap fun u =>
      (G.1.filter fun v => decide (u ≠ v ∧ (u, v) ∉ G.2 ∧ (v, u) ∉ G.2)).map fun v => (u, v))
    (encProd (encList encNat) (encList (encProd encNat encNat)))
    (encList (encProd encNat encNat)) := by
  simp only [Bool.decide_and, decide_not]
  fun_prop (config := { maxTransitionDepth := 0 })

-- The exponent is unary; the binary output may have length linear in that unary input.
example {α : Type} {enc : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k enc encNat) (q : Polynomial ℕ) :
    ComputableInPolyTime (fun a => 3 * (k a * 2 ^ q.eval (enc a).length)) enc encNat := by
  fun_prop (config := { maxTransitionDepth := 0 })

-- Raw bits and framed Boolean lists retain distinct input certificates.
example {α : Type} {enc : α ↪ List Bool} (values : α → List Bool) (test : α → Bool → Bool)
    (hvalues : ComputableInPolyTime values enc encBits)
    (htest : ComputableInPolyTime (fun p : α × Bool => test p.1 p.2)
      (encProd enc encBool) encBool) :
    ComputableInPolyTime (fun a => (values a).any (test a)) enc encBool := by
  fail_if_success (clear hvalues; fun_prop (config := { maxTransitionDepth := 0 }))
  fail_if_success (clear htest; fun_prop (config := { maxTransitionDepth := 0 }))
  fun_prop (config := { maxTransitionDepth := 0 })

-- The domain endpoint keeps its complete deterministic callback and unary parameter contracts.
example {α : Type} {enc : α ↪ List Bool} {V : (α × List Bool) × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd (encProd enc encBits) encBits) encBool)
    (R Z : Polynomial ℕ) :
    ComputableInPolyTime (fun x : α × List Bool =>
      Cslib.Complexity.Toda.sharpTest (fun r z => V ((x.1, r), z)) (R.eval (enc x.1).length)
        (Z.eval (enc x.1).length) x.2) (encProd enc encBits) encBool := by
  apply Cslib.Complexity.Toda.computableInPolyTime_sharpTest hV
  · exact ComputableInPolyTime.fst enc encBits
  · exact (ComputableInPolyTime.unary_eval R).comp
      ((ComputableInPolyTime.encoding_length enc).comp (ComputableInPolyTime.fst enc encBits))
  · exact (ComputableInPolyTime.unary_eval Z).comp
      ((ComputableInPolyTime.encoding_length enc).comp (ComputableInPolyTime.fst enc encBits))
  · exact ComputableInPolyTime.snd enc encBits

-- Framing and padding shapes from SavedPrediction and OneWayNormalization.
example {α : Type} (encoding : α ↪ List Bool) : ComputableInPolyTime
    (fun pair : α × List Bool => pair.2 ++ encProd encoding encBits (pair.1, pair.2.reverse))
    (encProd encoding encBits) encBits := by
  fun_prop (config := { maxTransitionDepth := 0 })

example : ComputableInPolyTime
    (fun word : List Bool => Cslib.BitString.padWord (word.length - 3) word) encBits encBits := by
  fun_prop (config := { maxTransitionDepth := 0 })

example {α : Type} {input : α ↪ List Bool} (bound : α → ℕ) (word : α → List Bool)
    (hbound : ComputableInPolyTime bound input encUnary)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => Cslib.BitString.padWord (bound a) (word a)) input encBits := by
  fail_if_success (clear hbound; fun_prop (config := { maxTransitionDepth := 0 }))
  fail_if_success (clear hword; fun_prop (config := { maxTransitionDepth := 0 }))
  fun_prop (config := { maxTransitionDepth := 0 })

-- Seed polynomial and Stretch slicing obligations.
example (c d : ℕ) : ComputableInPolyTime (fun n : ℕ => c * (n + 1) ^ d)
    encUnary encUnary := by
  fun_prop (config := { maxTransitionDepth := 0 })

example (target : ℕ → ℕ) (htarget : ComputableInPolyTime target encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => p.2.take (target p.1))
      (encProd encUnary encBits) encBits := by
  fail_if_success (clear htarget; fun_prop (config := { maxTransitionDepth := 0 }))
  fun_prop (config := { maxTransitionDepth := 0 })

-- A fixed power certificate must not become a uniform unary runtime-exponent certificate.
example : True := by
  fail_if_success
    have : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 ^ p.2)
        (encProd encUnary encUnary) encUnary := by
      fun_prop (config := { maxTransitionDepth := 0 })
  trivial

private def repeatWord (p : ℕ × List Bool) : List Bool :=
  (fun state => p.2 ++ state)^[p.1] []

example : repeatWord (0, [true]) = [] := rfl
example : repeatWord (2, [true, false]) = [true, false, true, false] := rfl

-- A runtime word is captured by every step; the loop count remains unary.
example : ComputableInPolyTime repeatWord (encProd encUnary encBits) encBits := by
  unfold repeatWord
  apply ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (growth := fun p => p.2.length)
  case hcount => exact ComputableInPolyTime.fst encUnary encBits
  case hinit => exact ComputableInPolyTime.const []
  case hstep => fun_prop (config := { maxTransitionDepth := 0 })
  case hbound =>
    constructor
    · exact (ComputableInPolyTime.snd encUnary encBits).polyBounded_length
    · intro p state
      simp only [encBits_apply, List.length_append]
      omega

private def repeatPerElement {α : Type} (p : List α × List Bool) : List Bool :=
  p.1.foldl (fun state _ => p.2 ++ state) []

example : repeatPerElement (([] : List ℕ), [true]) = [] := rfl
example : repeatPerElement ([3, 4], [true]) = [true, true] := rfl

-- Framed elements and raw accumulator bits have distinct encodings and full joint callbacks.
example {α : Type} (item : α ↪ List Bool) :
    ComputableInPolyTime (repeatPerElement (α := α))
      (encProd (encList item) encBits) encBits := by
  unfold repeatPerElement
  apply ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := item) (growth := fun p => p.2.length)
  case hinit => exact ComputableInPolyTime.const []
  case hcompute =>
    refine ⟨ComputableInPolyTime.fst (encList item) encBits, ?_, inferInstance, inferInstance⟩
    fun_prop (config := { maxTransitionDepth := 0 })
  case hbound =>
    constructor
    · exact (ComputableInPolyTime.snd (encList item) encBits).polyBounded_length
    · intro p state value _
      simp only [encBits_apply, List.length_append]
      omega

-- Binary encoding boundary checks.
example : encIntBin (-3) ≠ encIntBin 3 := by decide
example : encNat ((13 : ℕ) / 5) ≠ [] := by decide

end CslibFrontierTests.PlainAutomationSupport

namespace CslibFrontierTests.PlainCapturedAndPPT

open Cslib Cslib.Probability Turing.MultiTapeTM

example {α β γ : Type} {input : α ↪ List Bool} {sample : β ↪ List Bool}
    {output : γ ↪ List Bool} {program : α → ProbComp β} {callback : α → β → γ}
    (hp : IsPPTOn input sample program)
    (hf : ComputableInPolyTime (fun p => callback p.1 p.2) (encProd input sample) output) :
    IsPPTOn input output (fun a => callback a <$> program a) := by
  fail_if_success (clear hf; ppt)
  exact hp.map_with hf

-- The output retains an actual captured word as well as the sampled word.
example {source : ℕ × List Bool → ProbComp (List Bool)}
    (hs : IsPPTOn (encProd encUnary encBits) encBits source) :
    IsPPTOn (encProd encUnary encBits) encBits
      (fun a => (fun word => a.2 ++ word) <$> source a) := by
  apply hs.map_with
  fun_prop

example {α β γ : Type} {input : α ↪ List Bool} {middle : β ↪ List Bool}
    {output : γ ↪ List Bool} {program : β → Cslib.ProbComp γ} {prepare : α → β}
    (hprogram : IsPPTOn middle output program)
    (hprepare : ComputableInPolyTime prepare input middle) :
    IsPPTOn input output (fun a => program (prepare a)) := by
  fail_if_success (clear hprepare; fun_prop)
  fail_if_success (clear hprogram; fun_prop)
  fun_prop

example {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool} {f : α → β}
    (h : ComputableInPolyTime f input output) :
    IsPPTOn input output (fun a => pure (f a)) := by
  fail_if_success (clear h; fun_prop)
  fun_prop

end CslibFrontierTests.PlainCapturedAndPPT

namespace CslibFrontierTests.PlainLawfulBEq

open Turing.MultiTapeTM

example {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    [BEq β] [hlawful : LawfulBEq β] {left right : α → β}
    (hleft : ComputableInPolyTime left input output)
    (hright : ComputableInPolyTime right input output) :
    ComputableInPolyTime (fun a => left a == right a) input encBool := by
  fail_if_success (clear hright; fun_prop)
  fail_if_success (clear hlawful; fun_prop)
  exact hleft.beq hright

example {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime (fun p : List Bool × List Bool => f p.1 == f p.2)
      (encProd encBits encBits) encBool := by
  fail_if_success (clear hf; fun_prop)
  fun_prop

example : ComputableInPolyTime (fun p : List Bool × List Bool => p.1 == p.2)
    (encProd encBits encBits) encBool := by
  fun_prop

end CslibFrontierTests.PlainLawfulBEq

namespace CslibFrontierTests.PlainDegreeDerived

open Turing.MultiTapeTM

assert_not_exists Turing.MultiTapeTM.ComputableTidilyInDegree
assert_not_exists Turing.MultiTapeTM.ComputableTidilyInDegree.foldl'
assert_not_exists Turing.MultiTapeTM.ComputableTidilyInDegree.findWith

-- Composition keeps degree zero instead of silently raising the output degree to one.
example {α β γ : Type} {i : α ↪ List Bool} {m : β ↪ List Bool}
    {o : γ ↪ List Bool} {f : β → γ} {g : α → β}
    (hf : ComputableInDegree f m o 0 0) (hg : ComputableInDegree g i m 0 0) :
    ComputableInDegree (fun a => f (g a)) i o 0 0 := by
  simpa only [Function.comp_def, Nat.mul_zero, max_self] using hf.comp hg

-- A genuine fold client has constant output, independently of its linear resource bound.
example : ComputableInDegree (fun _ : List Bool => false) encBits encBool 1 0 := by
  have h := ComputableInDegree.foldl' (encIn := encBits) (encA := encBool) (encL := encBits)
    (list := fun _ : List Bool => []) (init := fun _ => false) (step := fun b _ => b)
    (ComputableInDegree.const []) (ComputableInDegree.const false)
    (ComputableInDegree.fst encBool encBool) (b := 0) (B := fun _ => 1)
    (DegreeBounded.const 1) (fun _ _ _ => by simp)
  simpa using h

-- The list client composes a migrated operation with an existing projection provider.
example : ComputableInDegree (fun p : (ℕ × Bool) × Bool => List.replicate p.1.1 p.1.2)
    (encProd (encProd encUnary encBool) encBool) (encList encBool) 3 2 := by
  simpa [Function.comp_def] using (ComputableInDegree.replicate encBool).comp
    (ComputableInDegree.fst (encProd encUnary encBool) encBool)

-- A nonempty left fold records the last bit. Reversing traversal changes this result.
example : ComputableInDegree
    (fun _ : List Bool => ([true, false] : List Bool).foldl (fun _ b => b) true)
    encBits encBool 1 0 := by
  have h := ComputableInDegree.foldl' (encIn := encBits) (encA := encBool) (encL := encBits)
    (list := fun _ : List Bool => [true, false]) (init := fun _ => true)
    (step := fun _ b => b)
    (ComputableInDegree.const [true, false]) (ComputableInDegree.const true)
    (ComputableInDegree.snd encBool encBool) (b := 0) (B := fun _ => 1)
    (DegreeBounded.const 1) (fun _ _ _ => by simp)
  simpa using h

example : ([true, false] : List Bool).foldl (fun _ b => b) true = false := rfl
example : ([true, false] : List Bool).reverse.foldl (fun _ b => b) true = true := rfl

-- Ordinary list clients use the first match and preserve the surviving elements' order.
example : ComputableInDegree
    (fun l : List Bool => l.find? fun b => b) (encList encBool) (encSilentOption encBool) 2 1 := by
  simpa using ComputableInDegree.findWith
    (ComputableInDegree.snd encBool encBool) (ComputableInDegree.const false)
    (ComputableInDegree.of_eq (encIn := encList encBool) fun _ => rfl)

example : ComputableInDegree
    (fun l : List Bool => l.filter fun b => b) (encList encBool) (encList encBool) 2 1 := by
  simpa using ComputableInDegree.filterWith
    (ComputableInDegree.snd encBool encBool) (ComputableInDegree.const false)
    (ComputableInDegree.of_eq (encIn := encList encBool) fun _ => rfl)

example : ComputableInDegree
    (fun l : List Bool => l.map fun b => b) (encList encBool) (encList encBool) 3 2 := by
  simpa using ComputableInDegree.mapWith
    (ComputableInDegree.snd encBool encBool)
    ((ComputableInDegree.const false).mono (d' := 1) (e' := 1) (by omega) (by omega))
    (ComputableInDegree.of_eq (encIn := encList encBool) fun _ => rfl)

example : ([false, true, false] : List Bool).find? (fun _ => true) = some false := rfl
example : ([false, true, false] : List Bool).filter (fun _ => true) = [false, true, false] := rfl
example : ([false, true, false] : List Bool).map (fun b => b) = [false, true, false] := rfl

end CslibFrontierTests.PlainDegreeDerived

namespace CslibFrontierTests.PlainDerivedGuards

open Turing.MultiTapeTM

run_cmd do
  let env ← Lean.getEnv
  for name in [`Turing.MultiTapeTM.ComputableTidilyInPolyTime.decide_or,
      `Turing.MultiTapeTM.ComputableTidilyInPolyTime.decide_ne,
      `Turing.MultiTapeTM.ComputableTidilyInPolyTime.bool_beq] do
    if env.contains name then throwError "retired tidy guard provider: {name}"

example {α : Type} {input : α ↪ List Bool} {left right : α → Prop}
    [∀ a, Decidable (left a)] [∀ a, Decidable (right a)]
    (hl : ComputableInPolyTime (fun a => decide (left a)) input encBool)
    (hr : ComputableInPolyTime (fun a => decide (right a)) input encBool) :
    ComputableInPolyTime (fun a => decide (left a ∨ right a)) input encBool := by
  fun_prop (config := { maxTransitionDepth := 0 })

-- Zero is a valid charged-space envelope, even with unbounded input and nonempty output.
example : ComputableInSpaceWithOutput (fun _ : List Bool => [true, false]) encBits encBits
    (fun _ => 0) :=
  (ComputableInSpaceWithOutput.constZero (encIn := encBits) (encB := encBits) [true]).append
    (ComputableInSpaceWithOutput.constZero (encIn := encBits) (encB := encBits) [false])
      (fun _ => rfl)

-- Logspace concatenation does not require charging the output against the logarithmic budget.
example : ComputableInLogSpace (fun w : List Bool => w ++ w) encBits encBits :=
  ComputableInLogSpace.append
    (ComputableInLogSpace.of_eq fun _ => rfl)
    (ComputableInLogSpace.of_eq fun _ => rfl) (fun _ => rfl)

end CslibFrontierTests.PlainDerivedGuards

namespace CslibFrontierTests.PlainPolyTimeListsClosure

open Turing.MultiTapeTM ComputableInPolyTime

private def captured (p : Bool × List Bool) : List (Bool × Bool) :=
  p.2.reverse.map (fun bit => (p.1, bit))

example : ComputableInPolyTime captured (encProd encBool (encList encBool))
    (encList (encProd encBool encBool)) := by
  unfold captured
  apply mapWithInput
  · exact listReverseWithInput (snd _ _)
  · fun_prop

example : captured (true, [false, true, true]) =
    [(true, true), (true, true), (true, false)] := rfl

example : captured (false, [false, true, true]) =
    [(false, true), (false, true), (false, false)] := rfl

private def selected (p : Bool × List Bool) : List Bool :=
  p.2.filter (fun bit => bit == p.1)

example : ComputableInPolyTime selected (encProd encBool encBits) encBits := by
  unfold selected
  apply bitsFilterWithInput (snd _ _)
  fun_prop

example : selected (true, [false, true, false, true]) = [true, true] := rfl
example : ([true, false, true] : List Bool).getD (2 ^ 100) false = false := by decide
example : Cslib.BitString.boundedBinaryValue 2 [true, false, true] = 2 := by decide

example : ∃ t s : ℕ → ℕ, Cslib.PolynomiallyBounded t ∧ Cslib.PolynomiallyBounded s ∧
    ComputableInTimeAndSpace selected (encProd encBool encBits) encBits
      (fun p => t (encProd encBool encBits p).length)
      (fun p => s (encProd encBool encBits p).length +
        ((encProd encBool encBits p).length + 1) ^ 7) := by
  have hc : ComputableInPolyTime selected (encProd encBool encBits) encBits := by
    unfold selected
    apply bitsFilterWithInput (snd _ _)
    fun_prop
  obtain ⟨t, s, ht, hs, hmachine⟩ := hc
  exact ⟨t, s, ht, hs, hmachine.mono (fun _ => le_rfl)
    (fun _ => Nat.le_add_right _ _)⟩

-- A nonempty constant output needs no work cells; output is separate from workspace.
example : ∃ t : ℕ → ℕ, Cslib.PolynomiallyBounded t ∧
    ComputableInTimeAndSpace (fun _ : List Bool => [true, false, true]) encBits encBits
      (fun word => t word.length) (fun _ => 0) := by
  obtain ⟨c, h⟩ := computableInTimeAndSpace_of_const
    (encIn := encBits) (encOut := encBits) [true, false, true]
  exact ⟨fun _ => c, by fun_prop, h⟩

end CslibFrontierTests.PlainPolyTimeListsClosure

namespace CslibFrontierTests.PlainPolyTimeTermination

open Turing.MultiTapeTM

private def init (b : Bool) : ℕ := if b then 2 else 0
private def step (n : ℕ) : ℕ := n - 1
private def rounds (b : Bool) : ℕ := if b then 1 else 0

example : ∃ c d, ComputableInTimeAndSpace (fun b : Bool => if b then 1 else 0)
    encBool encUnary
    (fun b => c * ((if b then 1 else 0) + 1) * (2 + (encBool b).length + 1) ^ d)
    (fun b => c * (2 + (encBool b).length + 1) ^ d) := by
  have hinit : ComputableInPolyTime init encBool encUnary := .of_finite _
  have hstep : ComputableInPolyTime step encUnary encUnary :=
    ComputableInPolyTime.unary_sub' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  have hfin : ComputableInPolyTime (id : ℕ → ℕ) encUnary encUnary := .id'
  have hl : ∀ b, ∀ n ≤ rounds b, (encUnary (step^[n] (init b))).length ≤ 2 := by
    intro b n hn
    cases b with
    | false =>
      have hn0 : n = 0 := by simpa [rounds] using hn
      subst n
      simp [init, encUnary_apply]
    | true =>
      have hn1 : n ≤ 1 := by simpa [rounds] using hn
      have hn01 : n = 0 ∨ n = 1 := by omega
      rcases hn01 with rfl | rfl <;>
        simp [init, step, encUnary_apply]
  have hne : ∀ b, ∀ n < rounds b, encUnary (step^[n + 1] (init b)) ≠ [] := by
    intro b n hn
    cases b with
    | false => simp [rounds] at hn
    | true =>
      have hn0 : n = 0 := by simpa [rounds] using hn
      subst n
      simp [init, step, encUnary_apply]
  have hnil : ∀ b, encUnary (step^[rounds b + 1] (init b)) = [] := by
    intro b
    cases b <;> simp [rounds, init, step, Function.iterate_succ_apply', encUnary_apply]
  obtain ⟨c, d, h⟩ := exists_computableInTimeAndSpace_iterateWhile hinit hstep hfin
    (r := rounds) (l := fun _ => 2) hl hne hnil
  have hout : (fun b : Bool => id (step^[rounds b] (init b))) =
      (fun b => if b then 1 else 0) := by
    funext b
    cases b <;> rfl
  rw [hout] at h
  exact ⟨c, d, h⟩

end CslibFrontierTests.PlainPolyTimeTermination
