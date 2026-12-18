/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Closed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Simulation
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction

/-!
# Fair-coin machines with external oracle calls

`runOracle` fixes the coin program of the common machine interpreter and exposes its word-based
external channels. The two effects use disjoint query types: external handlers cannot choose
the machine's private coins. Every live instruction draws one fresh fair bit; query writing and
reply reading still use ordinary machine instructions.

## Main definitions

* `Turing.MultiTapePTM.runOracleConfigFrom`: the clocked configuration run as a `ProbOracleComp`
  program.
* `Turing.MultiTapePTM.runOracle`: the clocked output run as a `ProbOracleComp` program.
* `Turing.MultiTapePTM.ofClosed`: a closed machine with unused external channels.

## Main results

* `Turing.MultiTapePTM.run_interpret_runOracleConfigFrom_add_of_halted`,
  `Turing.MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted`,
  `Turing.MultiTapePTM.run_interpret_runOracle_eq_of_halted`: direct clock monotonicity once every
  supported run has halted.
* `Turing.MultiTapePTM.length_output_runOracle_le`: the clock bounds supported output lengths.
* `Turing.MultiTapePTM.run_interpret_runOracleConfigFrom_ofDeterministic`,
  `Turing.MultiTapePTM.run_interpret_runOracle_ofDeterministic`: deterministic embedding preserves
  configurations, outputs, and external oracle state.
* `Turing.MultiTapePTM.runOracle_ofClosed`,
  `Turing.MultiTapePTM.runWith_runOracleConfigFrom_ofClosed`: a closed machine's oracle run is its
  sampled closed run.
* `Turing.MultiTapePTM.runOracle_eq_sample_runClosed`,
  `Turing.MultiTapePTM.runOracleConfigFrom_empty`: without external channels, the oracle run is the
  sampled closed run.

## References

Adapts the oracle run from the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8` to the common machine and typed sum interface.
-/

@[expose] public section

namespace Turing.MultiTapePTM

open Cslib Cslib.Probability MultiTapeMachine

variable {k : ℕ} {Symbol State Operation OracleState : Type} {input : List Symbol}
  [DecidableEq Operation]

/-- Retain the complete configuration of an open fair-coin run with external word queries. -/
noncomputable def runOracleConfigFrom (machine : MultiTapePTM k Symbol State Operation)
    (fuel : ℕ) (cfg : Config k Symbol State Operation input) :
    ProbOracleComp (fun _ : Operation × List Symbol => List Symbol)
      (Config k Symbol State Operation input) :=
  machine.runConfigFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op word => ProbOracleComp.query (op, word)) fuel cfg

/-- Use private fair coins and submit each channel's accumulated word to the external oracle. -/
noncomputable def runOracle (machine : MultiTapePTM k Symbol State Operation)
    (fuel : ℕ) (input : List Symbol) :
    ProbOracleComp (fun _ : Operation × List Symbol => List Symbol) (List Symbol) :=
  machine.run (ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op word => ProbOracleComp.query (op, word)) fuel input

/-- `runOracle` is the output projection of `runOracleConfigFrom` from the initial configuration. -/
theorem runOracle_eq_map (machine : MultiTapePTM k Symbol State Operation) (fuel : ℕ)
    (input : List Symbol) :
    machine.runOracle fuel input =
      (fun final => final.tapes.output) <$>
        machine.runOracleConfigFrom fuel (machine.initialConfig input) := rfl

omit [DecidableEq Operation] in
/-- Drawing one fair bit in `ProbOracleComp` leaves the external oracle state unchanged. -/
theorem run_interpret_sample_uniform_bool
    (oracle : Operation × List Symbol → StateT OracleState PMF (List Symbol)) (s : OracleState) :
    ProbOracleComp.runWith oracle (ProbOracleComp.sample (ProbComp.uniform Bool)) s =
      (PMF.uniformOfFintype Bool).map (fun bit => (bit, s)) := by
  simp only [ProbOracleComp.runWith_sample, ProbComp.eval_uniform]

/-- Padding a halted oracle run preserves the joint configuration and external state
distribution. -/
theorem run_interpret_runOracleConfigFrom_add_of_halted
    (machine : MultiTapePTM k Symbol State Operation)
    (oracle : Operation × List Symbol → StateT OracleState PMF (List Symbol))
    (cfg : Config k Symbol State Operation input) (fuel padding : ℕ) (s : OracleState)
    (hhalt : ∀ final ∈ (ProbOracleComp.runWith oracle (machine.runOracleConfigFrom fuel cfg)
        s).support,
      final.1.tapes.state = none) :
    ProbOracleComp.runWith oracle (machine.runOracleConfigFrom (fuel + padding) cfg) s =
      ProbOracleComp.runWith oracle (machine.runOracleConfigFrom fuel cfg) s := by
  simp only [ProbOracleComp.runWith_eq_run_interpret] at hhalt ⊢
  exact MultiTapeMachine.run_interpret_runConfigFrom_add_of_halted machine _ _ _ cfg fuel padding
    s hhalt

/-- Any larger clock gives the same joint configuration and external state distribution after a
halting bound. -/
theorem run_interpret_runOracleConfigFrom_eq_of_halted
    (machine : MultiTapePTM k Symbol State Operation)
    (oracle : Operation × List Symbol → StateT OracleState PMF (List Symbol))
    (cfg : Config k Symbol State Operation input) {fuel larger : ℕ} (hle : fuel ≤ larger)
    (s : OracleState)
    (hhalt : ∀ final ∈ (ProbOracleComp.runWith oracle (machine.runOracleConfigFrom fuel cfg)
        s).support,
      final.1.tapes.state = none) :
    ProbOracleComp.runWith oracle (machine.runOracleConfigFrom larger cfg) s =
      ProbOracleComp.runWith oracle (machine.runOracleConfigFrom fuel cfg) s := by
  simpa only [Nat.add_sub_of_le hle] using
    run_interpret_runOracleConfigFrom_add_of_halted machine oracle cfg fuel (larger - fuel) s hhalt

/-- Any larger clock gives the same joint output and external state distribution after a halting
bound. -/
theorem run_interpret_runOracle_eq_of_halted
    (machine : MultiTapePTM k Symbol State Operation)
    (oracle : Operation × List Symbol → StateT OracleState PMF (List Symbol))
    (input : List Symbol) {fuel larger : ℕ} (hle : fuel ≤ larger) (s : OracleState)
    (hhalt : ∀ final ∈ (ProbOracleComp.runWith oracle
        (machine.runOracleConfigFrom fuel (machine.initialConfig input)) s).support,
      final.1.tapes.state = none) :
    ProbOracleComp.runWith oracle (machine.runOracle larger input) s =
      ProbOracleComp.runWith oracle (machine.runOracle fuel input) s := by
  simp only [runOracle_eq_map, ProbOracleComp.runWith_map,
    run_interpret_runOracleConfigFrom_eq_of_halted machine oracle _ hle s hhalt]

/-- Arbitrarily long oracle replies cannot bypass the cost of writing the output. -/
theorem length_output_runOracle_le (machine : MultiTapePTM k Symbol State Operation)
    (oracle : Operation × List Symbol → StateT OracleState PMF (List Symbol))
    (fuel : ℕ) (input output : List Symbol) (s s' : OracleState)
    (h : (output, s') ∈ (ProbOracleComp.runWith oracle (machine.runOracle fuel input)
        s).support) : output.length ≤ fuel := by
  have hbound := MultiTapeMachine.length_output_runFrom_le machine
    (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op word => ProbOracleComp.query
      (spec := fun _ : Operation × List Symbol => List Symbol) (op, word))
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle) fuel
    (machine.initialConfig input) s s' output (by
      rw [← ProbOracleComp.runWith_eq_run_interpret]
      exact h)
  simpa only [initialConfig, Cfg.init, List.length_nil, Nat.zero_add] using hbound

/-- A deterministic machine embedded in `MultiTapePTM` preserves channels and external state. -/
theorem run_interpret_runOracleConfigFrom_ofDeterministic
    (machine : MultiTapeTM k Symbol State)
    (oracle : Operation × List Symbol → StateT OracleState PMF (List Symbol))
    (fuel : ℕ) (cfg : Config k Symbol State Operation input) (s : OracleState) :
    ProbOracleComp.runWith oracle ((ofDeterministic machine).runOracleConfigFrom fuel cfg) s =
      PMF.pure ({ cfg with tapes := machine.runFrom cfg.tapes fuel }, s) := by
  rw [ProbOracleComp.runWith_eq_run_interpret]
  apply run_interpret_runConfigFrom_ofDeterministic machine _ _ _ (PMF.uniformOfFintype Bool)
    (fun state => ?_) fuel cfg s
  rw [← ProbOracleComp.runWith_eq_run_interpret]
  exact run_interpret_sample_uniform_bool oracle state

/-- A deterministic run ignores the external oracle and preserves its full private state. -/
theorem run_interpret_runOracle_ofDeterministic (machine : MultiTapeTM k Symbol State)
    (oracle : Operation × List Symbol → StateT OracleState PMF (List Symbol))
    (fuel : ℕ) (input : List Symbol) (s : OracleState) :
    ProbOracleComp.runWith oracle ((ofDeterministic machine).runOracle fuel input) s =
      PMF.pure ((machine.runFrom (machine.initCfg input) fuel).output, s) := by
  rw [runOracle_eq_map, ProbOracleComp.runWith_map,
    run_interpret_runOracleConfigFrom_ofDeterministic, PMF.pure_map]
  rfl

/-- A closed fair-coin machine with external channels that it never reads or writes. -/
def ofClosed (machine : MultiTapePTM k Symbol State) : MultiTapePTM k Symbol State Operation where
  initial := machine.initial
  tr state symbol work _ bit := match machine.tr state symbol work Empty.elim bit with
    | .step action _ _ => .step action (fun _ => none) (fun _ => 0)
    | .query oracle _ => oracle.elim

/-- Running a closed machine with external channels retains the channels unchanged and samples its
closed configuration run. -/
private theorem runOracleConfigFrom_ofClosed (machine : MultiTapePTM k Symbol State) (fuel : ℕ)
    (ch : Operation → Channel Symbol) (cfg : Config k Symbol State Empty input) :
    (ofClosed (Operation := Operation) machine).runOracleConfigFrom fuel
        { tapes := cfg.tapes, channels := ch } =
      (fun final => { tapes := final.tapes, channels := ch }) <$>
        ProbOracleComp.sample (machine.runClosedConfigFrom fuel cfg) := by
  let embed (c : Config k Symbol State Empty input) : Config k Symbol State Operation input :=
    { tapes := c.tapes, channels := ch }
  have hsim := MultiTapeMachine.runConfigFrom_map machine
    (ofClosed (Operation := Operation) machine)
    (fun choices => choices <$> ProbOracleComp.sample
      (spec := fun _ : Operation × List Symbol => List Symbol) (ProbComp.uniform Bool))
    (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun oracle _ => oracle.elim) (fun op word => ProbOracleComp.query (op, word)) embed
    (fun c => by
      cases hs : c.tapes.state with
      | none => simp [MultiTapeMachine.runConfigFrom, embed, hs]
      | some state =>
        have hanswer : c.answerSymbols = Empty.elim := funext fun oracle => oracle.elim
        dsimp only [embed]
        simp only [MultiTapeMachine.runConfigFrom, hs, hanswer, bind_map_left, map_bind]
        congr 1 with bit : 1
        cases htr : machine.tr state c.tapes.inputSymbol c.tapes.workTapeSymbols Empty.elim bit with
        | step action symbol move =>
          simp only [ofClosed, htr, map_pure]
          congr 1
          refine Config.ext rfl (funext fun op => ?_)
          cases hop : ch op
          simp [Config.step, hop]
        | query oracle next => exact oracle.elim)
  change MultiTapeMachine.runConfigFrom (ofClosed (Operation := Operation) machine) _ _ fuel
    (embed cfg) = _
  rw [hsim]
  simp only [runClosedConfigFrom, MultiTapePTM.runConfigFrom, ProbOracleComp.sample,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_map,
    MultiTapeMachine.interpret_runConfigFrom]
  congr 2 with oracle : 1
  exact oracle.elim

/-- Evaluating a closed machine's configuration run with external channels preserves the channels
and external oracle state. -/
theorem runWith_runOracleConfigFrom_ofClosed (machine : MultiTapePTM k Symbol State)
    (oracle : Operation × List Symbol → StateT OracleState PMF (List Symbol))
    (fuel : ℕ) (ch : Operation → Channel Symbol)
    (cfg : Config k Symbol State Empty input) (s : OracleState) :
    ProbOracleComp.runWith oracle
        ((ofClosed (Operation := Operation) machine).runOracleConfigFrom fuel
          { tapes := cfg.tapes, channels := ch }) s =
      (ProbComp.eval (machine.runClosedConfigFrom fuel cfg)).map
        (fun final => ({ tapes := final.tapes, channels := ch }, s)) := by
  rw [runOracleConfigFrom_ofClosed, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample,
    PMF.map_comp]
  rfl

/-- Running a closed machine with external channels samples its closed run: the program makes no
external call, so it preserves every external oracle state. -/
theorem runOracle_ofClosed (machine : MultiTapePTM k Symbol State) (fuel : ℕ)
    (input : List Symbol) :
    (ofClosed (Operation := Operation) machine).runOracle fuel input =
      ProbOracleComp.sample (machine.runClosed fuel input) := by
  rw [runOracle_eq_map]
  change (fun final => final.tapes.output) <$>
      (ofClosed (Operation := Operation) machine).runOracleConfigFrom fuel
        { tapes := (machine.initialConfig input).tapes, channels := fun _ => {} } = _
  rw [runOracleConfigFrom_ofClosed, Functor.map_map, runClosed_eq_map, ProbOracleComp.sample_map]

/-- Running an oracle configuration with an `Empty` operation signature samples its closed run. -/
theorem runOracleConfigFrom_empty (M : MultiTapePTM k Symbol State) (fuel : ℕ)
    (cfg : Config k Symbol State Empty input) :
    M.runOracleConfigFrom fuel cfg = ProbOracleComp.sample (M.runClosedConfigFrom fuel cfg) := by
  simp only [runOracleConfigFrom, runClosedConfigFrom, runConfigFrom, ProbOracleComp.sample,
    OracleComp.substitute_eq_interpret, MultiTapeMachine.interpret_runConfigFrom]
  congr 2 with op : 1
  exact op.elim

/-- A machine without external channels never calls the external oracle: its oracle run is its
sampled closed run. -/
theorem runOracle_eq_sample_runClosed (machine : MultiTapePTM k Symbol State) (fuel : ℕ)
    (input : List Symbol) :
    machine.runOracle fuel input = ProbOracleComp.sample (machine.runClosed fuel input) := by
  rw [runOracle_eq_map, runOracleConfigFrom_empty, runClosed_eq_map, ProbOracleComp.sample_map]

/-- A closed machine's oracle run preserves every external oracle state and has the closed
output distribution. -/
theorem run_interpret_runOracle_ofClosed (machine : MultiTapePTM k Bool State)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool))
    (fuel : ℕ) (input : List Bool) (s : OracleState) :
    ProbOracleComp.runWith oracle ((ofClosed machine).runOracle fuel input) s =
      (ProbComp.eval (machine.runClosed fuel input)).map (·, s) := by
  rw [runOracle_ofClosed, ProbOracleComp.runWith_sample]

end Turing.MultiTapePTM
