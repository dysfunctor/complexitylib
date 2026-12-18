/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PolynomialClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Tactic.TypeStar

/-!
# Uniform strict PPT with external function oracles

`IsOraclePPTOn` uses one finite-control fair-coin machine and one polynomially bounded clock for
all inputs and all shared stateful oracle handlers. The certificate preserves the joint output and
final oracle state and requires every supported execution to halt (`final.1.tapes.state = none`)
within the clock, giving direct clock monotonicity (`IsOraclePPTOn.exists_halting_polyClock`).
Finite operation names are separate from unbounded word requests and replies. The clock charges
writing queries, reading replies and writing output, while the oracle's own computation is external.

Typed query encodings are not hidden inside this contract: any translation must separately
account for its computation. In particular, an unbounded oracle reply cannot be returned for
free. The machine clock bounds every supported output even when the handler returns a longer word.

`IsOraclePPTOn.of_polyClock` compiles any raw polynomial-clocked finite machine (without a halting
hypothesis) into an intrinsically halting certificate via
`Turing.MultiTapePTM.exists_polynomialClock`. `Oracle.Normalization` shows that every certificate
also has a clean realization with the same joint law, and `Oracle.Composition` composes
certificates.

## Main definitions

* `Cslib.Probability.FunctionOracleComp`: private randomness and named word requests/replies.
* `Cslib.Probability.IsOraclePPTOn`: halting joint stateful realization under a polynomially
  bounded clock.

## Main results

* `Cslib.Probability.IsOraclePPTOn.of_polyClock`, `Cslib.Probability.IsOraclePPTOn.of_machine`:
  construct certificates from raw polynomial-clocked finite machines.
* `Cslib.Probability.IsOraclePPTOn.exists_halting_polyClock`: extract a halting finite machine and
  explicit `c * (n + 1) ^ d` clock via direct fuel monotonicity.
* `Cslib.Probability.IsOraclePPTOn.length_le`: uniform bounds on supported encoded output lengths.
* `Turing.MultiTapeTM.ComputableInPolyTime.isOraclePPTOn`: deterministic functional programs are
  uniform oracle-PPT programs.

## References

Adapted from Computability/Probabilistic/Oracle.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, using the current encodings and `ProbOracleComp`.
-/

public section

namespace Cslib.Probability

/-- Private randomness and named external operations on word payloads. -/
abbrev FunctionOracleComp (Operation : Type) (α : Type*) :=
  ProbOracleComp (fun _ : Operation × List Bool => List Bool) α

/-- One finite machine and a polynomially bounded clock preserve the full interaction with every
shared stateful oracle and halt on every supported execution within the clock. The oracle's
computation is external; request construction, reply access, and output writing are ordinary
machine work. -/
@[fun_prop]
def IsOraclePPTOn {Operation : Type} {α β : Type*} [DecidableEq Operation]
    (input : α ↪ List Bool) (output : β ↪ List Bool)
    (program : α → FunctionOracleComp Operation β) : Prop :=
  Finite Operation ∧ ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
    (machine : Turing.MultiTapePTM k Bool Control Operation) (t : ℕ → ℕ),
    PolynomiallyBounded t ∧
    ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
      (ProbOracleComp.runWith oracle (program a) s).map (Prod.map output id) =
        ProbOracleComp.runWith oracle (machine.runOracle (t (input a).length) (input a)) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machine.runOracleConfigFrom (t (input a).length)
            (machine.initialConfig (input a))) s).support,
        final.1.tapes.state = none

namespace IsOraclePPTOn

variable {Operation : Type} {α β : Type*} [DecidableEq Operation]
  {input : α ↪ List Bool} {output : β ↪ List Bool}

/-- A fixed finite-control machine and polynomially bounded clock that halts on every supported
execution yield a strict oracle PPT certificate directly. -/
theorem of_halting_clock [Finite Operation] {k : ℕ} {Control : Type} [Finite Control]
    {program : α → FunctionOracleComp Operation β}
    (machine : Turing.MultiTapePTM k Bool Control Operation) {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t)
    (h : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
      (ProbOracleComp.runWith oracle (program a) s).map (Prod.map output id) =
        ProbOracleComp.runWith oracle (machine.runOracle (t (input a).length) (input a)) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machine.runOracleConfigFrom (t (input a).length)
            (machine.initialConfig (input a))) s).support,
        final.1.tapes.state = none) :
    IsOraclePPTOn input output program :=
  ⟨inferInstance, k, Control, inferInstance, machine, t, ht, h⟩

/-- A fixed finite-control machine and raw polynomial clock `c * (n + 1) ^ d` realize an oracle
PPT program, without requiring the source machine itself to halt at the cutoff. -/
theorem of_polyClock [Finite Operation] {k : ℕ} {Control : Type} [Finite Control]
    {program : α → FunctionOracleComp Operation β}
    (machine : Turing.MultiTapePTM k Bool Control Operation) (c d : ℕ)
    (h : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
      (ProbOracleComp.runWith oracle (program a) s).map (Prod.map output id) =
        ProbOracleComp.runWith oracle
          (machine.runOracle (c * ((input a).length + 1) ^ d) (input a)) s) :
    IsOraclePPTOn input output program := by
  obtain ⟨k', State', hfinite, target, c', d', htarget⟩ := machine.exists_polynomialClock c d
  refine ⟨inferInstance, k', State', hfinite, target, fun n => c' * (n + 1) ^ d',
    polynomiallyBounded_iff_le.mpr ⟨c', d', fun _ => le_rfl⟩, fun a State oracle s => ?_⟩
  obtain ⟨hout, hhalt⟩ := htarget (input a) _ State _
    (ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op word => ProbOracleComp.query (op, word))
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle)
    (PMF.uniformOfFintype Bool)
    (fun st => by simp only [ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform]) s
  rw [← ProbOracleComp.runWith_eq_run_interpret, ← ProbOracleComp.runWith_eq_run_interpret] at hout
  rw [← ProbOracleComp.runWith_eq_run_interpret] at hhalt
  exact ⟨(h a State oracle s).trans hout.symm, hhalt⟩

/-- A fixed finite-control machine and polynomial clock supply a certificate directly. -/
theorem of_machine [Finite Operation] {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Operation) (c d : ℕ) :
    IsOraclePPTOn input Turing.MultiTapeTM.encBits
      (fun a => machine.runOracle (c * ((input a).length + 1) ^ d) (input a)) :=
  of_polyClock machine c d fun _ _ _ _ => by
    simp only [Turing.MultiTapeTM.coe_encBits, Prod.map_id, PMF.map_id]

/-- Extract a finite-control machine and explicit polynomial clock `(c, d)` realizing `program` and
halting on every supported execution, using direct clock monotonicity. -/
theorem exists_halting_polyClock {program : α → FunctionOracleComp Operation β}
    (h : IsOraclePPTOn input output program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : Turing.MultiTapePTM k Bool Control Operation) (c d : ℕ),
      ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
        (ProbOracleComp.runWith oracle (program a) s).map (Prod.map output id) =
          ProbOracleComp.runWith oracle
            (machine.runOracle (c * ((input a).length + 1) ^ d) (input a)) s ∧
        ∀ final ∈ (ProbOracleComp.runWith oracle
            (machine.runOracleConfigFrom (c * ((input a).length + 1) ^ d)
              (machine.initialConfig (input a))) s).support,
          final.1.tapes.state = none := by
  obtain ⟨_, k, Control, hfinite, machine, t, ht, hrun⟩ := h
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp ht
  refine ⟨k, Control, hfinite, machine, c, d, fun a State oracle s => ?_⟩
  obtain ⟨hout, hhalt⟩ := hrun a State oracle s
  have hpad := hle (input a).length
  refine ⟨hout.trans (machine.run_interpret_runOracle_eq_of_halted oracle (input a) hpad s
    hhalt).symm, fun final hfinal => hhalt final ?_⟩
  rwa [machine.run_interpret_runOracleConfigFrom_eq_of_halted oracle _ hpad s hhalt] at hfinal

/-- Finiteness of the operation names is part of the certificate. -/
theorem finite_operations {program : α → FunctionOracleComp Operation β}
    (h : IsOraclePPTOn input output program) : Finite Operation := h.1

/-- Re-indexing inputs and re-encoding outputs along equal encoded words and equal encoded joint
output/state laws preserves `IsOraclePPTOn` with the same machine and clock. -/
theorem congr_enc {α' β' : Type*} {input' : α' ↪ List Bool} {output' : β' ↪ List Bool}
    {program : α → FunctionOracleComp Operation β}
    {program' : α' → FunctionOracleComp Operation β'}
    (h : IsOraclePPTOn input output program) (f : α' → α)
    (hinput : ∀ a', input' a' = input (f a'))
    (houtput : ∀ a' (State : Type)
      (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
      (ProbOracleComp.runWith oracle (program' a') s).map (Prod.map output' id) =
        (ProbOracleComp.runWith oracle (program (f a')) s).map (Prod.map output id)) :
    IsOraclePPTOn input' output' program' := by
  obtain ⟨hops, k, Control, hfinite, machine, t, ht, hrun⟩ := h
  refine ⟨hops, k, Control, hfinite, machine, t, ht, fun a' State oracle s => ?_⟩
  rw [houtput a' State oracle s, hinput a']
  exact hrun (f a') State oracle s

/-- Equality of the complete stateful semantics preserves the same clock. Output marginals
alone do not suffice, since later calls may observe the oracle's state. -/
theorem congr {program program' : α → FunctionOracleComp Operation β}
    (h : IsOraclePPTOn input output program)
    (heq : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (program a) s =
      ProbOracleComp.runWith oracle (program' a) s) : IsOraclePPTOn input output program' :=
  h.congr_enc id (fun _ => rfl) fun a State oracle s =>
    congrArg (PMF.map (Prod.map output id)) (heq a State oracle s).symm

/-- A program returning its declared encoding has the same strict oracle PPT certificates.
`β` stays in `Type` because `output <$> program a` uses homogeneous `Functor.map` into
`List Bool : Type`. -/
theorem iff_encoded {β : Type} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp Operation β} :
    IsOraclePPTOn input output program ↔
      IsOraclePPTOn input Turing.MultiTapeTM.encBits (fun a => output <$> program a) := by
  refine ⟨fun h => h.congr_enc id (fun _ => rfl) fun a State oracle s => ?_,
    fun h => h.congr_enc id (fun _ => rfl) fun a State oracle s => ?_⟩ <;>
    simp only [id_eq, ProbOracleComp.runWith_map, Turing.MultiTapeTM.coe_encBits, Prod.map_id,
      PMF.map_id]

/-- Every supported encoded output has polynomial length, independently of all oracle replies. -/
theorem length_le {program : α → FunctionOracleComp Operation β}
    (h : IsOraclePPTOn input output program) :
    ∃ c d : ℕ, ∀ a (State : Type)
      (oracle : Operation × List Bool → StateT State PMF (List Bool)) s s' result,
      (result, s') ∈ (ProbOracleComp.runWith oracle (program a) s).support →
      (output result).length ≤ c * ((input a).length + 1) ^ d := by
  obtain ⟨k, Control, _, machine, c, d, hrun⟩ := h.exists_halting_polyClock
  refine ⟨c, d, fun a State oracle s s' result hresult => ?_⟩
  have hmap : (output result, s') ∈
      ((ProbOracleComp.runWith oracle (program a) s).map (Prod.map output id)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨(result, s'), hresult, rfl⟩
  rw [(hrun a State oracle s).1] at hmap
  exact machine.length_output_runOracle_le oracle _ _ _ s s' hmap

end IsOraclePPTOn

end Cslib.Probability

/-- A plain deterministic certificate also works in the presence of arbitrary external oracles. -/
@[fun_prop]
theorem Turing.MultiTapeTM.ComputableInPolyTime.isOraclePPTOn
    {Operation : Type} {α β : Type*} [DecidableEq Operation] [Finite Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool} {f : α → β}
    (h : ComputableInPolyTime f input output) :
    Cslib.Probability.IsOraclePPTOn (Operation := Operation) input output
      (fun a => pure (f a)) := by
  obtain ⟨t, s, ht, _, k, State, hfinite, machine, hmachine⟩ := h
  refine ⟨inferInstance, k, State, hfinite, Turing.MultiTapePTM.ofDeterministic machine, t, ht,
    fun a OracleState oracle state => ?_⟩
  have hrun := (hmachine a).runFrom_of_le (le_refl (t (input a).length))
  refine ⟨?_, ?_⟩
  · rw [Cslib.ProbOracleComp.runWith_pure, PMF.pure_map,
      Turing.MultiTapePTM.run_interpret_runOracle_ofDeterministic]
    exact congrArg (fun word => PMF.pure (word, state)) hrun.2.symm
  · intro final hfinal
    rw [Turing.MultiTapePTM.run_interpret_runOracleConfigFrom_ofDeterministic,
      PMF.mem_support_pure_iff] at hfinal
    exact (congrArg (fun p => p.1.tapes.state) hfinal).trans hrun.1

attribute [irreducible] Cslib.Probability.IsOraclePPTOn
