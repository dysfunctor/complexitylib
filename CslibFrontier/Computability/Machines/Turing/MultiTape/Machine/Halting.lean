/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Program
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind

/-!
# Probabilistic halting, output, and block-simulation bounds for effectful machines

A halting bound concerns the control state of every supported run, rather than merely its
externally stopped output. Once the machine has halted, extra fuel preserves the whole joint
distribution of machine configuration and interpreter state.

The choice and query programs are explicit parameters, as in `runConfigFrom`. `HaltsWithin`
quantifies over every stateful `PMF` interpretation of those programs; it does not assert
efficiency of either handler. This module collects the `PMF`-dependent laws of `runConfigFrom`
(halting, supported output-length bounds, and bounded-block simulation) so that `Machine.Program`
and `Machine.Simulation` remain free of `PMF` and `ENNReal`.

## Main definitions

* `Turing.MultiTapeMachine.HaltsWithin`: all supported runs halt within the given clock.

## Main results

* `Turing.MultiTapeMachine.length_output_runConfigFrom_le`,
  `Turing.MultiTapeMachine.length_output_runFrom_le`: every supported execution writes at most one
  output symbol per instruction.
* `Turing.MultiTapeMachine.run_interpret_runConfigFrom_add_of_halted`: extra fuel has no effect
  once every supported run has halted.
* `Turing.MultiTapeMachine.HaltsWithin.mono`: a halting bound remains valid when increased.
* `Turing.MultiTapeMachine.run_interpret_runConfigFrom_mul_indexed`,
  `Turing.MultiTapeMachine.run_interpret_runConfigFrom_mul`: bounded block simulation preserving
  joint configuration and private interpreter state.

## References

Adapted from MultiTape/Oracle/Halting.lean and MultiTape/Oracle/Simulation.lean on the cslib
`crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8` to the common machine and typed
program interface.
-/

@[expose] public section

namespace Turing.MultiTapeMachine

open Cslib

universe u v w

variable {k : ℕ} {Symbol State Oracle : Type} {Query : Type u}
  {Choose : Type → Type v} {spec : OracleSpec.{u, 0} Query}
  [DecidableEq Oracle]
  (machine : MultiTapeMachine k Symbol State Oracle Choose)
  (choose : Choose (Action k Symbol State Oracle) → OracleComp spec (Action k Symbol State Oracle))
  (query : Oracle → List Symbol → OracleComp spec (List Symbol))

/-- Every supported execution writes at most one output symbol per instruction, regardless of
the sizes of oracle replies or the private state shared by the handlers. -/
theorem length_output_runConfigFrom_le {OracleState : Type} {input : List Symbol}
    (oracle : (q : Query) → StateT OracleState PMF (spec q)) (fuel : ℕ)
    (cfg final : Config k Symbol State Oracle input) (s s' : OracleState)
    (h : (final, s') ∈
      ((OracleComp.interpret oracle (machine.runConfigFrom choose query fuel cfg)).run s).support) :
    final.tapes.output.length ≤ cfg.tapes.output.length + fuel := by
  induction fuel generalizing cfg s with
  | zero =>
    simp only [runConfigFrom_zero, OracleComp.interpret_pure, StateT.run_pure,
      Probability.PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    simp [h.1]
  | succ fuel ih =>
    cases hs : cfg.tapes.state with
    | none =>
      simp only [runConfigFrom, hs, OracleComp.interpret_pure, StateT.run_pure,
        Probability.PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
      simp [h.1]
    | some state =>
      simp only [runConfigFrom, hs, OracleComp.interpret_bind, StateT.run_bind,
        Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at h
      obtain ⟨⟨action, nextState⟩, _, h⟩ := h
      cases action with
      | step action symbol move =>
        have hout := ih (cfg.step action symbol move) nextState h
        have hstep : (cfg.step action symbol move).tapes.output.length ≤
            cfg.tapes.output.length + 1 := by
          simp only [Config.step, Turing.Action.apply, List.length_append]
          exact Nat.add_le_add_left action.output.length_toList_le _
        lia
      | query op next =>
        simp only [OracleComp.interpret_bind, StateT.run_bind,
          Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at h
        obtain ⟨⟨answer, nextState⟩, _, h⟩ := h
        have hout := ih (cfg.receive op next answer) nextState h
        simp only [Config.receive] at hout
        lia

/-- Observing only the output preserves the supported-output bound. -/
theorem length_output_runFrom_le {OracleState : Type} {input : List Symbol}
    (oracle : (q : Query) → StateT OracleState PMF (spec q)) (fuel : ℕ)
    (cfg : Config k Symbol State Oracle input) (s s' : OracleState) (output : List Symbol)
    (h : (output, s') ∈
      ((OracleComp.interpret oracle (machine.runFrom choose query fuel cfg)).run s).support) :
    output.length ≤ cfg.tapes.output.length + fuel := by
  simp only [runFrom, OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map,
    PMF.mem_support_map_iff] at h
  obtain ⟨⟨final, finalState⟩, hfinal, heq⟩ := h
  rw [← (Prod.mk.inj heq).1]
  exact machine.length_output_runConfigFrom_le choose query oracle fuel cfg final s finalState
    hfinal

/-- Every supported execution halts within `fuel`, against every stateful interpreter. -/
def HaltsWithin (fuel : ℕ) (input : List Symbol) : Prop :=
  ∀ (OracleState : Type) (oracle : (q : Query) → StateT OracleState PMF (spec q))
    (s : OracleState) (final : Config k Symbol State Oracle input) (s' : OracleState),
    (final, s') ∈ ((OracleComp.interpret oracle
      (machine.runConfigFrom choose query fuel (machine.initialConfig input))).run s).support →
    final.tapes.state = none

/-- Once every supported execution has halted, extra time preserves the complete distribution. -/
theorem run_interpret_runConfigFrom_add_of_halted {OracleState : Type} {input : List Symbol}
    (oracle : (q : Query) → StateT OracleState PMF (spec q))
    (cfg : Config k Symbol State Oracle input) (fuel padding : ℕ) (s : OracleState)
    (hhalt : ∀ result ∈
      ((OracleComp.interpret oracle (machine.runConfigFrom choose query fuel cfg)).run s).support,
      result.1.tapes.state = none) :
    (OracleComp.interpret oracle
      (machine.runConfigFrom choose query (fuel + padding) cfg)).run s =
      (OracleComp.interpret oracle (machine.runConfigFrom choose query fuel cfg)).run s := by
  rw [runConfigFrom_add, OracleComp.interpret_bind, StateT.run_bind,
    Probability.PMF.monad_bind_eq_bind]
  conv_rhs => rw [← PMF.bind_pure
    ((OracleComp.interpret oracle (machine.runConfigFrom choose query fuel cfg)).run s)]
  apply Probability.PMF.bind_congr_on_support
  rintro ⟨final, s'⟩ hfinal
  simp [runConfigFrom_halted machine choose query _ final (hhalt _ hfinal)]

variable {machine choose query}

/-- Any larger clock gives the same joint distribution once a halting bound is known. -/
theorem HaltsWithin.run_interpret_runConfigFrom_eq {fuel : ℕ} {input : List Symbol}
    (h : machine.HaltsWithin choose query fuel input) {OracleState : Type}
    (oracle : (q : Query) → StateT OracleState PMF (spec q))
    (larger : ℕ) (s : OracleState) (hle : fuel ≤ larger) :
    (OracleComp.interpret oracle
      (machine.runConfigFrom choose query larger (machine.initialConfig input))).run s =
      (OracleComp.interpret oracle
        (machine.runConfigFrom choose query fuel (machine.initialConfig input))).run s := by
  simpa only [Nat.add_sub_of_le hle] using
    machine.run_interpret_runConfigFrom_add_of_halted choose query oracle
      (machine.initialConfig input) fuel (larger - fuel) s
      (fun result hresult => h _ oracle s result.1 result.2 hresult)

/-- A halting bound remains valid when increased. -/
theorem HaltsWithin.mono {fuel larger : ℕ} {input : List Symbol}
    (h : machine.HaltsWithin choose query fuel input) (hle : fuel ≤ larger) :
    machine.HaltsWithin choose query larger input := by
  intro OracleState oracle s final s' hfinal
  rw [h.run_interpret_runConfigFrom_eq oracle larger s hle] at hfinal
  exact h OracleState oracle s final s' hfinal

/-- Padding a halting run also preserves its output and the final private state. -/
theorem HaltsWithin.run_interpret_run_eq {fuel : ℕ} {input : List Symbol}
    (h : machine.HaltsWithin choose query fuel input) {OracleState : Type}
    (oracle : (q : Query) → StateT OracleState PMF (spec q))
    (larger : ℕ) (s : OracleState) (hle : fuel ≤ larger) :
    (OracleComp.interpret oracle (machine.run choose query larger input)).run s =
      (OracleComp.interpret oracle (machine.run choose query fuel input)).run s := by
  simp only [run, runFrom, OracleComp.interpret_map, StateT.run_map,
    h.run_interpret_runConfigFrom_eq oracle larger s hle]

/-- A bounded simulation may update its embedding after each source instruction.
All private interpreter state is retained, including state shared by coin and oracle programs. -/
theorem run_interpret_runConfigFrom_mul_indexed {k' : ℕ}
    {Symbol' State' Oracle' OracleState : Type} {Choose' : Type → Type w}
    {input : List Symbol} {input' : List Symbol'} [DecidableEq Oracle']
    (source : MultiTapeMachine k Symbol State Oracle Choose)
    (target : MultiTapeMachine k' Symbol' State' Oracle' Choose')
    (choose : Choose (Action k Symbol State Oracle) →
      OracleComp spec (Action k Symbol State Oracle))
    (choose' : Choose' (Action k' Symbol' State' Oracle') →
      OracleComp spec (Action k' Symbol' State' Oracle'))
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (query' : Oracle' → List Symbol' → OracleComp spec (List Symbol'))
    (delay fuel : ℕ)
    (embed : ℕ → Config k Symbol State Oracle input → Config k' Symbol' State' Oracle' input')
    (oracle : (q : Query) → StateT OracleState PMF (spec q))
    (hstep : ∀ i, i < fuel → ∀ cfg s,
      (OracleComp.interpret oracle
        (target.runConfigFrom choose' query' delay (embed i cfg))).run s =
        ((OracleComp.interpret oracle (source.runConfigFrom choose query 1 cfg)).run s).map
          (fun (final, s') => (embed (i + 1) final, s')))
    (cfg : Config k Symbol State Oracle input) (s : OracleState) :
    (OracleComp.interpret oracle
      (target.runConfigFrom choose' query' (delay * fuel) (embed 0 cfg))).run s =
      ((OracleComp.interpret oracle (source.runConfigFrom choose query fuel cfg)).run s).map
        (fun (final, s') => (embed fuel final, s')) := by
  induction fuel generalizing embed cfg s with
  | zero => simp
  | succ fuel ih =>
    rw [show delay * (fuel + 1) = delay + delay * fuel by lia,
      target.runConfigFrom_add, OracleComp.interpret_bind, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, hstep 0 (by lia), PMF.bind_map]
    rw [show fuel + 1 = 1 + fuel by lia, source.runConfigFrom_add,
      OracleComp.interpret_bind, StateT.run_bind, Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    simp only [Function.comp_def]
    congr 1 with result : 1
    simpa [Nat.add_comm] using ih (fun i => embed (i + 1))
      (fun i hi => hstep (i + 1) (by lia)) result.1 result.2

/-- Simulating one instruction by a block of `delay` instructions preserves every bounded run. -/
theorem run_interpret_runConfigFrom_mul {k' : ℕ}
    {Symbol' State' Oracle' OracleState : Type} {Choose' : Type → Type w}
    {input : List Symbol} {input' : List Symbol'} [DecidableEq Oracle']
    (source : MultiTapeMachine k Symbol State Oracle Choose)
    (target : MultiTapeMachine k' Symbol' State' Oracle' Choose')
    (choose : Choose (Action k Symbol State Oracle) →
      OracleComp spec (Action k Symbol State Oracle))
    (choose' : Choose' (Action k' Symbol' State' Oracle') →
      OracleComp spec (Action k' Symbol' State' Oracle'))
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (query' : Oracle' → List Symbol' → OracleComp spec (List Symbol'))
    (embed : Config k Symbol State Oracle input → Config k' Symbol' State' Oracle' input')
    (delay : ℕ) (oracle : (q : Query) → StateT OracleState PMF (spec q))
    (hstep : ∀ cfg s,
      (OracleComp.interpret oracle
        (target.runConfigFrom choose' query' delay (embed cfg))).run s =
        ((OracleComp.interpret oracle (source.runConfigFrom choose query 1 cfg)).run s).map
          (fun (final, s') => (embed final, s')))
    (fuel : ℕ) (cfg : Config k Symbol State Oracle input) (s : OracleState) :
    (OracleComp.interpret oracle
      (target.runConfigFrom choose' query' (delay * fuel) (embed cfg))).run s =
      ((OracleComp.interpret oracle (source.runConfigFrom choose query fuel cfg)).run s).map
        (fun (final, s') => (embed final, s')) :=
  run_interpret_runConfigFrom_mul_indexed source target choose choose' query query' delay fuel
    (fun _ => embed) oracle (fun _ _ => hstep) cfg s

end Turing.MultiTapeMachine
