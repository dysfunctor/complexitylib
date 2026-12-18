/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Sequential
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic
import CslibFrontier.Probability.PMF.Bind

/-!
# Sequencing fair-coin machines

Sampling a coin commutes with mapping the selected action. Thus the common machine sequencing
theorem applies directly, without an additional probabilistic compiler or interpreter.
The coin program is explicit: the result also applies to stateful, nonuniform coin sources.

## Main definitions

* `Turing.MultiTapePTM.seq`: the common compiler specialized to Boolean-indexed transitions.

## Main results

* `Turing.MultiTapePTM.run_interpret_runConfigFrom_seq`: two halting bounds add while preserving
  the whole joint distribution of configuration and private interpreter state.

## References

The common proof in `MultiTape.Machine.Sequential` adapts the cslib `crypto` branch's
MultiTape/Oracle/Sequential.lean at `5ff69ca93402e7c947208dc56396d6d86203ccd8`.
-/

@[expose] public section

namespace Turing

namespace MultiTapeMachine

open Cslib Sequential

universe u v

section SequentialPMF

variable {k : ℕ} {Symbol State₀ State₁ Oracle : Type} {Query : Type u}
  {Choose : Type → Type v} {spec : OracleSpec.{u, 0} Query} {input : List Symbol}
  [Functor Choose] [DecidableEq Oracle]
  (first : MultiTapeMachine k Symbol State₀ Oracle Choose)
  (second : MultiTapeMachine k Symbol State₁ Oracle Choose)
  (choose : {α : Type} → Choose α → OracleComp spec α)
  (hchoose : ∀ {α β : Type} (f : α → β) (choices : Choose α),
    choose (f <$> choices) = f <$> choose choices)
  (query : Oracle → List Symbol → OracleComp spec (List Symbol))

include hchoose

/-- Sequential halting bounds add even when the first stopping time depends on random choices.
The equality retains the final configuration and the interpreter's private state. -/
theorem run_interpret_runConfigFrom_seq {OracleState : Type}
    (oracle : (q : Query) → StateT OracleState PMF (spec q))
    (cfg : Config k Symbol State₀ Oracle input) (firstTime secondTime : ℕ) (s : OracleState)
    (hfirst : ∀ result ∈
      ((OracleComp.interpret oracle
        (first.runConfigFrom choose query firstTime cfg)).run s).support,
      result.1.tapes.state = none)
    (hsecond : ∀ result ∈
      ((OracleComp.interpret oracle
        (first.runConfigFrom choose query firstTime cfg)).run s).support,
      ∀ final ∈ ((OracleComp.interpret oracle
        (second.runConfigFrom choose query secondTime
          (start second result.1))).run result.2).support,
        final.1.tapes.state = none) :
    (OracleComp.interpret oracle ((first.seq second).runConfigFrom choose query
      (firstTime + secondTime) (left second cfg))).run s =
      ((OracleComp.interpret oracle (first.runConfigFrom choose query firstTime cfg)).run s).bind
        (fun result => ((OracleComp.interpret oracle
          (second.runConfigFrom choose query secondTime (start second result.1))).run result.2).map
          (fun (final, s') => (right final, s'))) := by
  induction firstTime generalizing cfg s with
  | zero =>
    have hhalt := hfirst (cfg, s) (by simp)
    simp only [Nat.zero_add, runConfigFrom_zero, OracleComp.interpret_pure, StateT.run_pure,
      Probability.PMF.monad_pure_eq_pure, PMF.pure_bind]
    rw [left_halted second cfg hhalt, Sequential.runConfigFrom_right first second choose hchoose,
      OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map]
  | succ firstTime ih =>
    by_cases hhalt : cfg.tapes.state = none
    · have hsecond' := hsecond (cfg, s) (by simp [hhalt])
      simp only [runConfigFrom_halted first choose query _ cfg hhalt, OracleComp.interpret_pure,
        StateT.run_pure, Probability.PMF.monad_pure_eq_pure, PMF.pure_bind]
      rw [left_halted second cfg hhalt, Sequential.runConfigFrom_right first second choose hchoose,
        OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map,
        Nat.add_comm (firstTime + 1) secondTime,
        run_interpret_runConfigFrom_add_of_halted second choose query oracle _
          secondTime (firstTime + 1) s hsecond']
    · have hsplit : firstTime + 1 = 1 + firstTime := by lia
      have hstep : firstTime + 1 + secondTime = 1 + (firstTime + secondTime) := by lia
      rw [hstep, runConfigFrom_add,
        Sequential.runConfigFrom_one first second choose hchoose query cfg hhalt,
        OracleComp.interpret_bind, StateT.run_bind, Probability.PMF.monad_bind_eq_bind,
        OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map, PMF.bind_map]
      rw [hsplit, runConfigFrom_add, OracleComp.interpret_bind, StateT.run_bind,
        Probability.PMF.monad_bind_eq_bind, PMF.bind_bind]
      apply Probability.PMF.bind_congr_on_support
      rintro ⟨next, s'⟩ hnext
      dsimp only [Function.comp_def]
      apply ih
      · intro final hfinal
        apply hfirst final
        rw [hsplit, runConfigFrom_add, OracleComp.interpret_bind, StateT.run_bind,
          Probability.PMF.monad_bind_eq_bind]
        exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨(next, s'), hnext, hfinal⟩
      · intro final hfinal
        apply hsecond final
        rw [hsplit, runConfigFrom_add, OracleComp.interpret_bind, StateT.run_bind,
          Probability.PMF.monad_bind_eq_bind]
        exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨(next, s'), hnext, hfinal⟩

/-- A deterministic preparation phase hands its exact restored configuration to the continuation. -/
theorem run_interpret_runConfigFrom_seq_pure {OracleState : Type}
    (oracle : (q : Query) → StateT OracleState PMF (spec q))
    (cfg ready : Config k Symbol State₀ Oracle input) (firstTime secondTime : ℕ) (s : OracleState)
    (hfirst : (OracleComp.interpret oracle
      (first.runConfigFrom choose query firstTime cfg)).run s = PMF.pure (ready, s))
    (hready : ready.tapes.state = none)
    (hsecond : ∀ final ∈ ((OracleComp.interpret oracle
      (second.runConfigFrom choose query secondTime (start second ready))).run s).support,
      final.1.tapes.state = none) :
    (OracleComp.interpret oracle ((first.seq second).runConfigFrom choose query
      (firstTime + secondTime) (left second cfg))).run s =
      ((OracleComp.interpret oracle
        (second.runConfigFrom choose query secondTime (start second ready))).run s).map
        (fun (final, s') => (right final, s')) := by
  rw [run_interpret_runConfigFrom_seq first second choose hchoose query oracle cfg firstTime
    secondTime s (by simpa [hfirst] using hready) (by simpa [hfirst] using hsecond), hfirst,
    PMF.pure_bind]

/-- Observing only the output gives the usual monadic sequencing law under the same bounds. -/
theorem run_interpret_runFrom_seq {OracleState : Type}
    (oracle : (q : Query) → StateT OracleState PMF (spec q))
    (cfg : Config k Symbol State₀ Oracle input) (firstTime secondTime : ℕ) (s : OracleState)
    (hfirst : ∀ result ∈
      ((OracleComp.interpret oracle
        (first.runConfigFrom choose query firstTime cfg)).run s).support,
      result.1.tapes.state = none)
    (hsecond : ∀ result ∈
      ((OracleComp.interpret oracle
        (first.runConfigFrom choose query firstTime cfg)).run s).support,
      ∀ final ∈ ((OracleComp.interpret oracle
        (second.runConfigFrom choose query secondTime
          (start second result.1))).run result.2).support,
        final.1.tapes.state = none) :
    (OracleComp.interpret oracle ((first.seq second).runFrom choose query
      (firstTime + secondTime) (left second cfg))).run s =
      ((OracleComp.interpret oracle (first.runConfigFrom choose query firstTime cfg)).run s).bind
        (fun result => (OracleComp.interpret oracle
          (second.runFrom choose query secondTime (start second result.1))).run result.2) := by
  have h := congrArg (PMF.map (fun result => (result.1.tapes.output, result.2)))
    (run_interpret_runConfigFrom_seq first second choose hchoose query oracle cfg firstTime
      secondTime s hfirst hsecond)
  simpa [runFrom, OracleComp.interpret_map, StateT.run_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def, right] using h

end SequentialPMF

end MultiTapeMachine

namespace MultiTapePTM

open Cslib MultiTapeMachine MultiTapeMachine.Sequential

variable {k : ℕ} {Symbol State₀ State₁ Oracle Query OracleState : Type}
  {spec : OracleSpec.{0, 0} Query} {input : List Symbol} [DecidableEq Oracle]

/-- The common sequential compiler specialized to Boolean-indexed transitions. -/
abbrev seq (first : MultiTapePTM k Symbol State₀ Oracle)
    (second : MultiTapePTM k Symbol State₁ Oracle) :
    MultiTapePTM k Symbol (State₀ ⊕ State₁) Oracle :=
  MultiTapeMachine.seq first second

/-- Sequencing retains every tape and private state, even for random stopping times.
Both phases must actually halt within their bounds; clock exhaustion alone is insufficient. -/
theorem run_interpret_runConfigFrom_seq
    (first : MultiTapePTM k Symbol State₀ Oracle) (second : MultiTapePTM k Symbol State₁ Oracle)
    (coin : OracleComp spec Bool)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (oracle : (q : Query) → StateT OracleState PMF (spec q))
    (cfg : Config k Symbol State₀ Oracle input) (firstTime secondTime : ℕ) (s : OracleState)
    (hfirst : ∀ result ∈
      ((OracleComp.interpret oracle (first.runConfigFrom coin query firstTime cfg)).run s).support,
      result.1.tapes.state = none)
    (hsecond : ∀ result ∈
      ((OracleComp.interpret oracle (first.runConfigFrom coin query firstTime cfg)).run s).support,
      ∀ final ∈ ((OracleComp.interpret oracle
        (second.runConfigFrom coin query secondTime (start second result.1))).run result.2).support,
        final.1.tapes.state = none) :
    (OracleComp.interpret oracle ((first.seq second).runConfigFrom coin query
      (firstTime + secondTime) (left second cfg))).run s =
      ((OracleComp.interpret oracle (first.runConfigFrom coin query firstTime cfg)).run s).bind
        (fun result => ((OracleComp.interpret oracle
          (second.runConfigFrom coin query secondTime (start second result.1))).run result.2).map
          (fun (final, s') => (right final, s'))) := by
  exact MultiTapeMachine.run_interpret_runConfigFrom_seq first second
    (fun choices => choices <$> coin) (fun _ _ => by rw [Functor.map_map]; rfl)
    query oracle cfg firstTime secondTime s hfirst hsecond

end MultiTapePTM

end Turing
