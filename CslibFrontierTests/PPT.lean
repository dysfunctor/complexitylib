/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Cases
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Computational.GGM.Evaluation
import CslibFrontier.Tactic.PPT

/-!
# Closed PPT automation, monadic composition, and reducible program-shape tests

Covers deterministic loop reuse inside `ppt`, non-automation of `ProbComp.uniform (Fin 3)`,
deterministic embedding oracle-invariance, captured-input monadic pipelines, empty-left
`sumElimSnd`, reducible branch/loop dispatch, and bounded shared-encoding regressions
(`maxHeartbeats 12000`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PPT

open Cslib Cslib.Probability Turing.MultiTapeTM

/-! ### Closed PPT automation and deterministic embedding -/

example {α : Type} (input : α ↪ List Bool) (N C : α → ℕ)
    (call : α → ℕ → ℕ → Bool)
    (hN : ComputableInPolyTime N input encUnary)
    (hC : ComputableInPolyTime C input encUnary)
    (hcall : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => call p.1.1 p.1.2 p.2)
      (encProd (encProd input encUnary) encUnary) encBool) :
    IsPPTOn input encBool (fun a => pure
      (BitString.listStrictMajority ((List.range (N a)).map fun i =>
        ((List.range (C a)).map (call a i)).foldl Bool.xor false))) := by
  fail_if_success (clear hcall; ppt)
  ppt

-- Finite uniformity over `Fin 3` is intentionally not a strict fair-coin PPT automation rule.
example : True := by
  let encFin3 : Fin 3 ↪ List Bool := Fin.valEmbedding.trans encNat
  fail_if_success have : IsPPTOn encBits encFin3 (fun _ => ProbComp.uniform (Fin 3)) := by fun_prop
  trivial

example {input : List Bool} (machine : Turing.MultiTapeTM 0 Bool Unit) (fuel : ℕ)
    (cfg : Turing.MultiTapeMachine.Config 0 Bool Unit Bool input) (initial : ℕ) :
    (OracleComp.interpret (m := StateT ℕ PMF)
      (fun _ : Unit => modifyGet fun state => ([true], state + 1))
      ((Turing.MultiTapePTM.ofDeterministic machine).runConfigFrom (pure false)
        (fun _ _ => OracleComp.query ()) fuel cfg)).run initial =
      PMF.pure ({ cfg with tapes := machine.runFrom cfg.tapes fuel }, initial) := by
  apply Turing.MultiTapePTM.run_interpret_runConfigFrom_ofDeterministic
    (coinLaw := PMF.pure false)
  intro state
  simp

/-! ### Monadic capture, branching, GGM pipelines, and sum elimination -/

example : IsPPTOn encBits encBits (fun word => do
    let bit ← ProbComp.uniform Bool
    pure (if bit then word.reverse else word)) := by
  fun_prop

example {sample : List Bool → ProbComp Bool} (hsample : IsPPTOn encBits encBool sample) :
    IsPPTOn encBits encBits (fun word => do
      let first ← sample word
      let second ← sample word.reverse
      pure (first :: second :: word)) := by
  fun_prop

example {sample : List Bool → ProbComp (List Bool)} {generator : List Bool → List Bool}
    (hsample : IsPPTOn encBits encBits sample)
    (hgenerator : ComputableInPolyTime generator encBits encBits) :
    IsPPTOn encBits encBits (fun path => do
      let seed ← sample path
      pure (Crypto.GGM.eval generator seed path)) := by
  fun_prop

example {yes no : List Bool → ProbComp Bool}
    (hyes : IsPPTOn encBits encBool yes) (hno : IsPPTOn encBits encBool no) :
    IsPPTOn encBits encBool (fun word => if word = [] then yes word else no word.reverse) := by
  fun_prop

example (encEmpty : Empty ↪ List Bool) :
    IsPPTOn (encProd encBits (encSum encEmpty encBool)) encBool
      (fun p => p.2.elim (fun x => pure (isEmptyElim x : Bool)) (fun b => pure b)) :=
  IsPPTOn.sumElimSnd (inlFn := fun p : List Bool × Empty => pure (isEmptyElim p.2 : Bool))
    (inrFn := fun p : List Bool × Bool => pure p.2)
    (ComputableInPolyTime.of_finite _).isPPTOn (by fun_prop)

example {α β γ : Type} {input : α ↪ List Bool} {middle : β ↪ List Bool}
    {output : γ ↪ List Bool} {sample : α → ProbComp β} {finish : β → γ}
    (hs : IsPPTOn input middle sample) (hf : ComputableInPolyTime finish middle output) :
    IsPPTOn input output (fun a => finish <$> sample a) := by
  fail_if_success (clear hf; fun_prop)
  fun_prop

/-! ### Reducible program wrappers and bounded shared-encoding regressions -/

private noncomputable abbrev branch (word : List Bool) : ProbComp Bool :=
  if word.isEmpty then ProbComp.uniform Bool else pure false

example : IsPPTOn encBits encBool branch := by ppt

private abbrev loop (count : List Bool → ℕ) (initial : List Bool → List Bool)
    (step : List Bool → ProbComp (List Bool)) (word : List Bool) :=
  OracleComp.iterate (count word) step (initial word)

example (count : List Bool → ℕ) (initial : List Bool → List Bool)
    (step : List Bool → ProbComp (List Bool))
    (hc : ComputableInPolyTime count encBits encUnary)
    (hi : ComputableInPolyTime initial encBits encBits)
    (hs : IsPPTOn encBits encBits step)
    (hshrink : ∀ state next, next ∈ (ProbComp.eval (step state)).support →
      (encBits next).length ≤ (encBits state).length) :
    IsPPTOn encBits encBits (loop count initial step) := by ppt

example (count : List Bool → ℕ) (initial : List Bool → List Bool)
    (step : List Bool → ProbComp (List Bool)) (growth : ℕ)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hi : ComputableInPolyTime initial encBits encBits)
    (hs : IsPPTOn encBits encBits step)
    (hg : ∀ state next, next ∈ (ProbComp.eval (step state)).support →
      (encBits next).length ≤ (encBits state).length + growth) :
    IsPPTOn encBits encBits (loop count initial step) := by ppt

private abbrev capturedLoop (count : List Bool → ℕ) (initial : List Bool → List Bool)
    (step : List Bool → List Bool → ProbComp (List Bool)) (word : List Bool) :=
  OracleComp.iterate (count word) (step word) (initial word)

example (count : List Bool → ℕ) (initial : List Bool → List Bool)
    (step : List Bool → List Bool → ProbComp (List Bool)) (growth : List Bool → ℕ)
    (hc : ComputableInPolyTime count encBits encUnary)
    (hi : ComputableInPolyTime initial encBits encBits)
    (hs : IsPPTOn (encProd encBits encBits) encBits (fun p => step p.1 p.2))
    (hp : PolyBounded (fun word => (encBits word).length) growth)
    (hg : ∀ word state next, next ∈ (ProbComp.eval (step word state)).support →
      (encBits next).length ≤ (encBits state).length + growth word) :
    IsPPTOn encBits encBits (capturedLoop count initial step) := by ppt

-- Bounded shared-encoding regression (unary fact first).
set_option maxHeartbeats 12000 in
-- Keep the bounded heartbeat budget for shared-encoding tactic search.
example (sample : List Bool → ProbComp ℕ)
    (hUnary : IsPPTOn encBits encUnary sample) (_hBinary : IsPPTOn encBits encNat sample) :
    IsPPTOn encBits encBool (fun word => do
      let n ← sample word
      pure ((List.range n).foldl (fun parity _ => !parity) true)) := by
  ppt

-- Bounded shared-encoding regression (binary fact first).
set_option maxHeartbeats 12000 in
-- Keep the bounded heartbeat budget for shared-encoding tactic search.
example (sample : List Bool → ProbComp ℕ)
    (_hBinary : IsPPTOn encBits encNat sample) (hUnary : IsPPTOn encBits encUnary sample) :
    IsPPTOn encBits encBool (fun word => do
      let n ← sample word
      pure ((List.range n).foldl (fun parity _ => !parity) true)) := by
  ppt

/-! ### Universe polymorphism, halting extraction, and `Operation = Empty` unification -/

-- `IsPPTOn` and `IsOraclePPTOn` work across higher universes (`Type 1`).
example :
    IsPPTOn (Equiv.ulift.toEmbedding.trans encBool) (Equiv.ulift.toEmbedding.trans encBool)
      (fun x : ULift.{1} Bool => pure (ULift.up (!x.down))) := by
  have hdet : ComputableInPolyTime (fun x : ULift.{1} Bool => ULift.up (!x.down))
      (Equiv.ulift.toEmbedding.trans encBool) (Equiv.ulift.toEmbedding.trans encBool) := by
    have hnot : ComputableInPolyTime Bool.not encBool encBool := by fun_prop
    obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := hnot
    exact ⟨t, s, ht, hs, k, State, hfin, tm, fun x => htm x.down⟩
  exact hdet.isPPTOn

-- `IsPPTOn` coincides with `IsOraclePPTOn (Operation := Empty)` and extracts a halting witness
-- with direct clock monotonicity (`eval_runClosed_eq_of_halted`).
example {α β : Type*} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → ProbComp β} (h : IsPPTOn input output program) :
    IsOraclePPTOn (Operation := Empty) input output
      (fun a => ProbOracleComp.sample (program a)) ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : Turing.MultiTapePTM k Bool State)
      (c d : ℕ), ∀ a padding,
      (ProbComp.eval (program a)).map output =
        ProbComp.eval (machine.runClosed (c * ((input a).length + 1) ^ d + padding) (input a)) := by
  refine ⟨isPPTOn_iff_isOraclePPTOn_empty.mp h, ?_⟩
  obtain ⟨k, State, hfin, machine, c, d, hrun⟩ := h.exists_halting_polyClock
  refine ⟨k, State, hfin, machine, c, d, fun a padding => ?_⟩
  obtain ⟨hout, hhalt⟩ := hrun a
  exact hout.trans
    (machine.eval_runClosed_eq_of_halted (input a) (Nat.le_add_right _ padding) hhalt).symm

end CslibFrontierTests.PPT
