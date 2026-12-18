/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
meta import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
meta import Mathlib.Data.FinEnum
import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Tactic.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Tape
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic

/-!
# Finite control, finite-table, and finite-machine tests

Consolidated tests for finite dispatch, finite-table polytime/PPT programs, and finite multi-tape
machine storage and oracle channels.
-/

set_option linter.privateModule false

/-! ## Finite control and finite-table polynomial-time tests -/
/-! ## Finite dispatch retains captured data and charges every table entry and selected result. -/
namespace Section_FiniteControl
namespace CslibFrontierTests.FiniteControl

open Turing.MultiTapeTM Cslib Cslib.Probability

-- Stored table/index pairs use ordinary function application.
example : ComputableInPolyTime
    (fun pair : (Bool → List Bool) × Bool => pair.1 pair.2)
    (encProd (encPi encBits) encBool) encBits := by polytime

-- Computed tables and indices use the general application rule without a default value.
example {α Index Value : Type} [Fintype Index] {input : α ↪ List Bool}
    {enc : Value ↪ List Bool} {indexEnc : Index ↪ List Bool}
    (values : α → Index → Value) (index : α → Index)
    (hv : ComputableInPolyTime values input (encPi enc))
    (hi : ComputableInPolyTime index input indexEnc) :
    ComputableInPolyTime (fun a => values a (index a)) input enc := by
  fail_if_success (clear hv; polytime)
  fail_if_success (clear hi; polytime)
  polytime

-- Naming either computed component retains the same inference, including arbitrary encodings.
example {α Index Value : Type} [Fintype Index] {input : α ↪ List Bool}
    {enc : Value ↪ List Bool} {indexEnc : Index ↪ List Bool}
    (values : α → Index → Value) (index : α → Index)
    (hv : ComputableInPolyTime values input (encPi enc))
    (hi : ComputableInPolyTime index input indexEnc) :
    ComputableInPolyTime
      (fun a => let table := values a; let i := index a; table i) input enc := by polytime

-- The same application rule is available inside a deterministic return in a PPT program.
example {α Index Value : Type} [Fintype Index] {input : α ↪ List Bool}
    {enc : Value ↪ List Bool} {indexEnc : Index ↪ List Bool}
    (values : α → Index → Value) (index : α → Index)
    (hv : ComputableInPolyTime values input (encPi enc))
    (hi : ComputableInPolyTime index input indexEnc) :
    IsPPTOn input enc (fun a => pure (values a (index a))) := by ppt

-- A different encoding of the same index type uses the same lookup rule.
example : ComputableInPolyTime
    (fun pair : (Bool → List Bool) × Bool => pair.1 pair.2)
    (encProd (encPi encBits) (encFinEnum Bool)) encBits := by polytime

/-- info: [true, true] -/
#guard_msgs in
#eval encFinEnum (Fin 3) 2

/-- info: [true] -/
#guard_msgs in
#eval encFinEnum (Option Bool) (some true)

-- Computed update and lookup preserve unbounded words in all unselected entries.
example : ComputableInPolyTime
    (fun pair : (Bool → List Bool) × Bool =>
      Function.update pair.1 pair.2 (pair.1 pair.2).reverse)
    (encProd (encPi encBits) encBool) (encPi encBits) := by polytime

-- Naming the shared tuple gives the same program certificate.
example : ComputableInPolyTime
    (fun pair : (Bool → List Bool) × Bool =>
      let data := pair
      Function.update data.1 data.2 (data.1 data.2).reverse)
    (encProd (encPi encBits) encBool) (encPi encBits) := by polytime

-- Update and reversal expose their inner computed lookup to the same application rule.
example : ComputableInPolyTime
    (fun pair : (Bool → List Bool) × Bool =>
      let data := (pair.1, !pair.2)
      Function.update data.1 data.2 (data.1 data.2).reverse)
    (encProd (encPi encBits) encBool) (encPi encBits) := by
  polytime

-- The same nested update works with arbitrary framed element and index encodings.
example {α Index Value : Type} [Fintype Index] [DecidableEq Index]
    (input : α ↪ List Bool) (element : Value ↪ List Bool) (indexEnc : Index ↪ List Bool)
    (values : α → Index → List Value) (index : α → Index)
    (_replacement : α → List Value)
    (hv : ComputableInPolyTime values input (encPi (encList element)))
    (hi : ComputableInPolyTime index input indexEnc) :
    ComputableInPolyTime (fun a =>
      Function.update (values a) (index a) ((values a) (index a)).reverse)
      input (encPi (encList element)) := by
  fail_if_success (clear hv; polytime)
  fail_if_success (clear hi; polytime)
  fail_if_success
    have : ComputableInPolyTime
        (fun a => Function.update (values a) (index a) (_replacement a))
        input (encPi (encList element)) := by polytime
  polytime

-- Finite dispatch retains the original unbounded input in every branch.
example : ComputableInPolyTime
    (fun word : List Bool =>
      (fun choice w => if choice then w.reverse else w) word.isEmpty word)
    encBits encBits :=
  ComputableInPolyTime.finite_cases (tag := List.isEmpty)
    (branch := fun choice word => if choice then word.reverse else word)
    (by fun_prop) (fun choice => by cases choice <;> fun_prop)

-- Probabilistic branches may return both output and private state.
example : IsPPTOn encBits (encProd encBits encBits)
    (fun word : List Bool =>
      (fun choice w => if choice then pure (w.reverse, w) else pure (w, w.reverse))
        word.isEmpty word) :=
  IsPPTOn.finite_cases (tagEncoding := encBool) (tag := List.isEmpty)
    (branch := fun choice w =>
      if choice then pure (w.reverse, w) else pure (w, w.reverse))
    (by fun_prop) (fun choice => by cases choice <;> ppt)

private def encEmpty : Empty ↪ List Bool := ⟨Empty.elim, fun value => value.elim⟩

-- Empty finite control requires no fallback program or inhabited result type.
example : ComputableInPolyTime
    (fun a : Empty => (a.elim : Empty → Empty) a) encEmpty encEmpty :=
  ComputableInPolyTime.finite_cases
    (ComputableInPolyTime.id' (encIn := encEmpty)) (fun tag => tag.elim)

example : IsPPTOn encEmpty encEmpty
    (fun a : Empty => (a.elim : Empty → ProbComp Empty) a) :=
  IsPPTOn.finite_cases (ComputableInPolyTime.id' (encIn := encEmpty)) (fun tag => tag.elim)

-- A concrete branch selector combines finite control, unbounded state and independent sampling.
private noncomputable def choose (tag : Bool) (word : List Bool) :
    ProbComp (List Bool × List Bool) :=
  if tag then do
    let bit ← ProbComp.uniform Bool
    return (bit :: word, word)
  else pure (word.reverse, word)

example : IsPPTOn encBits (encProd encBits encBits) (fun word => choose word.isEmpty word) := by
  apply IsPPTOn.finite_cases (tagEncoding := encBool)
  · fun_prop
  · intro tag
    unfold choose
    ppt

end CslibFrontierTests.FiniteControl
end Section_FiniteControl

/-! ## Ordinary finite-table programs, with unbounded entries and empty types. -/
namespace Section_FiniteTables
namespace CslibFrontierTests.FiniteTables

open Cslib.Turing Turing.MultiTapeTM

-- All three words may grow with the input; the fixed table length does not bound their sizes.
private def rotateReverse (values : Fin 3 → List Bool) : Fin 3 → List Bool :=
  fun i => (values (i + 1)).reverse

example : ComputableInPolyTime rotateReverse (encPi encBits) (encPi encBits) := by
  unfold rotateReverse
  fun_prop

-- A computed update preserves and charges the other unbounded entries.
example : ComputableInPolyTime
    (fun values : Fin 3 → List Bool => Function.update values 0 (values 1 ++ values 2))
    (encPi encBits) (encPi encBits) := by polytime

-- A table of tapes supports ordinary projection and tape combinators.
example : ComputableInPolyTime
    (fun values : Fin 2 → BiTape (List Bool) =>
      Function.update values 0 ((values 0).write (values 1).head).moveLeft)
    (encPi (encBiTape encBits)) (encPi (encBiTape encBits)) := by fun_prop

-- Fixed tuples may capture the whole input in each entry.
example : ComputableInPolyTime
    (fun bits : List Bool => List.ofFn (fun _ : Fin 4 => bits.reverse))
    encBits (encList encBits) := by fun_prop

-- Aesop normalizes the tuple spelling to replication, including a symbolic fixed tuple length.
example (count : ℕ) : ComputableInPolyTime
    (fun bits : List Bool => List.ofFn (fun _ : Fin count => bits.reverse))
    encBits (encList encBits) := by polytime

example (count : ℕ) : ComputableInPolyTime
    (fun bits : List Bool => List.replicate count bits.reverse)
    encBits (encList encBits) := by fun_prop

-- Runtime replication computes its count in unary and charges every copy of an unbounded value.
example : ComputableInPolyTime
    (fun pair : ℕ × List Bool => List.replicate pair.1 pair.2)
    (encProd encUnary encBits) (encList encBits) := by polytime

private def encEmpty : Empty ↪ List Bool := ⟨Empty.elim, fun value => value.elim⟩

-- There is an empty table even when no entry value exists.
example : ComputableInPolyTime (fun _ : List Bool => (Empty.elim : Empty → Empty))
    encBits (encPi encEmpty) := by fun_prop

-- The projection API itself imposes no default-value hypothesis.
example {Index Value : Type} [Fintype Index] (enc : Value ↪ List Bool) (i : Index) :
    ComputableInPolyTime (fun values : Index → Value => values i) (encPi enc) enc := by
  fun_prop

example {Index Value : Type} [Fintype Index] [DecidableEq Index]
    (enc : Value ↪ List Bool) (i : Index) :
    ComputableInPolyTime
      (fun pair : (Index → Value) × Value => Function.update pair.1 i pair.2)
      (encProd (encPi enc) enc) (encPi enc) := by fun_prop

-- Unary ranks are bounded for each fixed finite type; no efficient growing enumeration is claimed.
example (tag : Fin 7) : (encFinEnum (Fin 7) tag).length < 7 := by
  simpa only [Nat.card_fin] using length_encFinEnum_lt tag
example (tag : Fin 7) : (encFinite (Fin 7) tag).length < 7 := by
  simpa using length_encFinite_lt tag

-- The bound includes all list framing, not only the values' own words.
example (values : Fin 3 → List Bool) {bound : ℕ} (h : ∀ i, (values i).length ≤ bound) :
    (encPi encBits values).length ≤ 3 * (2 * bound + 1) := by
  simpa using length_encPi_le encBits values h

end CslibFrontierTests.FiniteTables
end Section_FiniteTables

/-! ## Finite storage at negative heads, blank gaps, input boundaries, and stateful oracle calls. -/
namespace CslibFrontierTests.FiniteMachine

open Cslib Turing Turing.MultiTapeMachine
open Cslib.Turing

-- Write at positions zero and minus two, then leave the head over the intervening blank.
private def gapped : BiTape Bool :=
  (((BiTape.nil.step (some (some true), .neg)).step (none, .neg)).step
    (some (some false), .pos))

example : gapped.read (-1) = some false ∧ gapped.head = none ∧
    gapped.read 1 = some true ∧ gapped.spaceUsed = 3 := by decide

-- Writing a blank really erases the cell; the more distant nonblank cell remains.
example : (gapped.moveLeft.write none).read 0 = none ∧
    (gapped.moveLeft.write none).read 2 = some true := by decide

-- The simulation relation permits negative native heads, independently of finite storage.
example : (BiTape.nil.step (some (some true), .neg)).Represents
    (Function.update (fun _ : ℤ => none) (-7) (some true)) (-8) :=
  (BiTape.represents_nil (-7)).step (some (some true), .neg)

private def inputCfg : FiniteCfg 0 Bool Unit := FiniteCfg.init () [true, false]

-- Position one is the first input symbol; both boundary cells, including empty input, are blank.
example : inputCfg.inputSymbol = some true ∧
    ({ inputCfg with inputPos := 0 } : FiniteCfg 0 Bool Unit).inputSymbol = none ∧
    ({ inputCfg with inputPos := 3 } : FiniteCfg 0 Bool Unit).inputSymbol = none ∧
    (FiniteCfg.init (k := 0) () ([] : List Bool)).inputSymbol = none := by decide

private def channels : FiniteConfig 0 Bool Unit Bool where
  tapes := FiniteCfg.init () []
  channels channel := if channel then ([true], (BiTape.mk₁ [false]).moveLeft)
    else ([false], (BiTape.mk₁ [true, false]).moveRight)

-- Submission clears one buffer and resets its reply head, retaining the other channel's head.
example :
    let next := channels.receive true () [true, false]
    ((next.channels true).1, next.answerSymbols true,
      (next.channels false).1, next.answerSymbols false) = ([], some true, [false], some false) :=
  by decide

-- A one-instruction query may install a reply longer than its clock. Storage charges its length.
example (n : ℕ) : FiniteConfig.SpaceBound 0 1 n
    ((FiniteConfig.init (k := 0) (Oracle := Bool) () ([] : List Bool)).receive true ()
      (List.replicate n true)) :=
  (FiniteConfig.spaceBound_init () [] n).receive true () _ (by simp)

private def readHead : MultiTapePTM 0 Bool Bool Unit where
  initial := false
  tr state _ _ answer _ := if state then
    .step ⟨0, Fin.elim0, answer (), none⟩ (fun _ => none) (fun _ => 0)
    else .query () true

private abbrev Request := Bool × List Bool

private def choose (choices : Bool → Action 0 Bool Bool Unit) :
    OracleComp (fun _ : Request => List Bool) (Action 0 Bool Bool Unit) := do
  let reply ← OracleComp.query (true, [])
  return choices (reply.headD false)

private def query (_ : Unit) (word : List Bool) :
    OracleComp (fun _ : Request => List Bool) (List Bool) := OracleComp.query (false, word)

private def record (request : Request) : StateT (List Request) Id (List Bool) :=
  modifyGet fun history => (if request.1 then [true] else [false, true], history ++ [request])

-- Both live instructions perform their choice effect, even though the branches agree. The
-- query occurs between them; extra halted iterations perform neither choice nor query effects.
example : (OracleComp.interpret record
    (readHead.finiteRunFrom choose query 5 (FiniteConfig.init false []))).run [(false, [true])] =
      ([false], [(false, [true]), (true, []), (false, []), (true, [])]) := by rfl

-- The native machine has exactly the same program for every clock and input word.
example (fuel : ℕ) (input : List Bool) :
    readHead.finiteRunFrom choose query fuel (FiniteConfig.init false input) =
      MultiTapeMachine.run readHead choose query fuel input :=
  finiteRunFrom_init readHead choose query fuel input

private def counter (_ : Unit) : StateT ℕ ProbComp ℕ :=
  modifyGet fun count => (count, count + 1)

private def collect (values : List ℕ) : OracleComp (fun _ : Unit => ℕ) (List ℕ) := do
  let value ← OracleComp.query ()
  return values ++ [value]

-- Stateful substitution keeps the accumulated handler state, including the final update.
example : (OracleComp.interpret counter (OracleComp.iterate 3 collect [])).run 7 =
    pure ([7, 8, 9], 10) := by
  rw [OracleComp.run_interpret_iterate]
  rfl

end CslibFrontierTests.FiniteMachine

/-! ## Keep-prep-post finite-control composition and monotonicity tests -/
section ControlTimeKeepPrepPost
namespace CslibFrontierTests.ControlTimeKeepPrepPost

open Cslib Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM

-- Concrete `0`-boundary (`c = d = m = 0`) and positive arithmetic checks on all fields.
example :
    keepPrepSteps 0 0 (fun _ => 2) 0 = 6 ∧
      keepPrepPostSteps 0 0 (fun _ => 2) 0 = 16 ∧
      (keepPrepPostControlProfile 2 3 0 0 ⟨4, 5, fun _ => 2⟩).tapes = 6 ∧
      (keepPrepPostControlProfile 2 3 0 0 ⟨4, 5, fun _ => 2⟩).states = 8 ∧
      (keepPrepPostControlProfile 2 3 0 0 ⟨4, 5, fun _ => 2⟩).profile 0 = 16 ∧
      (keepPrepPostControlBudget 2 3 0 0 ⟨4, 5, 2⟩ 0).tapes = 6 ∧
      (keepPrepPostControlBudget 2 3 0 0 ⟨4, 5, 2⟩ 0).states = 8 ∧
      (keepPrepPostControlBudget 2 3 0 0 ⟨4, 5, 2⟩ 0).steps = 16 ∧
      keepPrepSteps 1 1 (fun _ => 2) 1 = 12 ∧
      keepPrepPostSteps 1 1 (fun _ => 2) 1 = 41 ∧
      (keepPrepPostControlProfile 2 3 1 1 ⟨4, 5, id⟩).tapes = 6 ∧
      (keepPrepPostControlProfile 2 3 1 1 ⟨4, 5, id⟩).states = 8 ∧
      (keepPrepPostControlProfile 2 3 1 1 ⟨4, 5, id⟩).profile 1 = 41 ∧
      (keepPrepPostControlBudget 2 3 1 1 ⟨4, 5, 2⟩ 1).tapes = 6 ∧
      (keepPrepPostControlBudget 2 3 1 1 ⟨4, 5, 2⟩ 1).states = 8 ∧
      (keepPrepPostControlBudget 2 3 1 1 ⟨4, 5, 2⟩ 1).steps = 41 := by
  decide

-- Nontrivial schedule dominance `T₁ ≤ T₂`, non-constant `T`, and quadratic polynomial closure.
example :
    keepPrepSteps 1 1 (fun k => k + 1) 1 ≤ keepPrepSteps 2 1 (fun k => 2 * k + 3) 2 ∧
      keepPrepPostSteps 1 1 (fun k => k + 1) 1 ≤ keepPrepPostSteps 2 1 (fun k => 2 * k + 3) 2 ∧
      keepPrepSteps 1 1 (fun k => k + 1) 1 ≤ keepPrepSteps 1 1 (fun _ => 4) 2 ∧
      keepPrepPostSteps 1 1 (fun k => k + 1) 1 ≤ keepPrepPostSteps 1 1 (fun _ => 4) 2 ∧
      PolynomiallyBounded (keepPrepSteps 1 2 (fun j => j ^ 2 + 1)) ∧
      PolynomiallyBounded (keepPrepPostSteps 1 2 (fun j => j ^ 2 + 1)) := by
  have ht : ∀ m, m + 1 ≤ 2 * m + 3 := fun _ => by omega
  have hT : ∀ j ≤ gluePoly 1 1 2, j + 1 ≤ 4 := fun j hj => by
    simp only [gluePoly] at hj
    omega
  have hquad : PolynomiallyBounded (fun j => j ^ 2 + 1) :=
    (PolynomiallyBounded.id.pow 2).add (.const 1)
  exact ⟨(keepPrepSteps_le (by omega) le_rfl ht 1).trans
      (keepPrepSteps_mono 2 1 (fun k => 2 * k + 3) (by omega)),
    (keepPrepPostSteps_le (by omega) le_rfl ht 1).trans
      (keepPrepPostSteps_mono 2 1 (fun k => 2 * k + 3) (by omega)),
    keepPrepSteps_le_const (by omega) hT,
    keepPrepPostSteps_le_const (by omega) hT,
    polynomiallyBounded_keepPrepSteps hquad,
    polynomiallyBounded_keepPrepPostSteps hquad⟩

-- Concrete `keepPrep` and `keepPrepPost` composition on `Bool × Bool` and `List Bool`.
example :
    (∃ t₀ s₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
        ∃ tp sp : ℕ, ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
          ComputesInControlTimeOn (encProd encBool encBool) (encProd encBool encBool)
            (tp + t₀) (sp + s₀)
            (fun p => keepPrepSteps c d T (encProd encBool encBool p).length)
            (fun p => (fun b => (p.1, b)) <$> (fun x : Bool => pure (!x)) p.2)) ∧
      (∃ t₀ s₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
        ∃ tp sp : ℕ, ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
          ComputesInControlTimeOn (encProd encBool encBool) encBool (tp + t₀) (sp + s₀)
            (fun p => keepPrepPostSteps c d T (encProd encBool encBool p).length)
            (fun p => do let b ← (fun x : Bool => pure (!x)) p.2; return (p.1 && b))) ∧
      (∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
        ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
          ∀ n : ℕ,
            WithinControlProfile (encProd encBits encBits) encBool n
              (keepPrepPostControlProfile kGlue sGlue c d B)
              (fun p : List Bool × List Bool => do
                let b ← (fun xs : List Bool => pure (xs.headD false)) p.2
                return (p.1.headD false && b))) := by
  have hkBool : ComputableInPolyTime (fun p : Bool × Bool => p.1)
      (encProd encBool encBool) encBool := by polytime
  have hpBool : ComputableInPolyTime (fun p : Bool × Bool => p.2)
      (encProd encBool encBool) encBool := by polytime
  have hpostBool : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
      (encProd encBool encBool) encBool := by polytime
  have hnotPPT : IsPPTOn encBool encBool (fun x : Bool => pure (!x)) := by ppt
  obtain ⟨B₁, hB₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn hnotPPT
  obtain ⟨t₀', s₀', c₀', d₀', hc₀', hd₀', hkp⟩ := exists_keepPrep_controlTime hkBool hpBool
  obtain ⟨t₀, s₀, c₁, d₁, hc₁, hd₁, hct⟩ :=
    exists_keepPrepPost_controlTime hkBool hpBool hpostBool
  have hkList : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
      (encProd encBits encBits) encBits := by polytime
  have hpList : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
      (encProd encBits encBits) encBits := by polytime
  have hpostList : ComputableInPolyTime (fun q : List Bool × Bool => q.1.headD false && q.2)
      (encProd encBits encBool) encBool := by polytime
  have hheadPPT : IsPPTOn encBits encBool (fun xs : List Bool => pure (xs.headD false)) := by ppt
  obtain ⟨B₂, hB₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn hheadPPT
  obtain ⟨kGlue, sGlue, c₂, d₂, hc₂, hd₂, hwp⟩ :=
    exists_withinControlProfile_keepPrepPost hkList hpList hpostList
  exact ⟨⟨t₀', s₀', c₀', d₀', hc₀', hd₀', B₁.tapes, B₁.states, B₁.profile, hB₁, hkp (hw₁ 0)⟩,
    ⟨t₀, s₀, c₁, d₁, hc₁, hd₁, B₁.tapes, B₁.states, B₁.profile, hB₁, hct (hw₁ 0)⟩,
    ⟨kGlue, sGlue, c₂, d₂, hc₂, hd₂, B₂, hB₂, fun n => hwp n B₂ _ (hw₂ n)⟩⟩

end CslibFrontierTests.ControlTimeKeepPrepPost
end ControlTimeKeepPrepPost
