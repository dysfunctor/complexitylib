/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.WithOracleInput
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm

/-!
# Efficient saved-coin replay of oracle-PPT programs

A native machine's replay receives its coins and ordinary input as one encoded pair. Its native
certificate charges decoding, tape preparation, and all replay instructions. Oracle requests and
replies retain their original channels and costs.

Every `IsOraclePPTOn` program consequently has a polynomial-length saved-coin representation whose
replay itself satisfies `IsOraclePPTOn`. Averaging those fixed-coin interactions recovers the joint
encoded output and external state for every stateful handler. This is a replay certificate; a
signature ROM reduction must still implement its query encodings, cache, signing, and freshness.

## Main results

* `Turing.MultiTapePTM.isOraclePPTOn_runCoins`: efficient replay from the full encoded input pair.
* `Turing.MultiTapePTM.runOracle_eq_bind_runCoins`: equivalence between running `machine.runOracle`
  under a stateful handler and averaging `machine.runCoins` over uniform saved coins.
* `Cslib.Probability.IsOraclePPTOn.exists_savedCoins`: an actual oracle-PPT program has efficient
  polynomial-coin replay with equality of its full stateful semantics.

## References

An original application of the native saved-coin compiler and the existing pre-sampling law
`MultiTapePTM.run_interpret_runConfigFrom_eq_coins`.
-/

public section

namespace Turing.MultiTapePTM

open Cslib Cslib.Probability MultiTapeTM

/-- Saved-coin replay is oracle-PPT in the complete encoded pair, including preparation. -/
@[fun_prop] theorem isOraclePPTOn_runCoins {k : ℕ} {Control Operation : Type}
    [Finite Control] [Finite Operation] [DecidableEq Operation]
    (machine : MultiTapePTM k Bool Control Operation) :
    IsOraclePPTOn (encProd encBits encBits) encBits
      (fun p : List Bool × List Bool =>
        machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2) := by
  obtain ⟨k', Control', hfinite, target, c, ht⟩ := machine.exists_oracleReplay
  let _ := hfinite
  refine IsOraclePPTOn.of_halting_clock target (t := fun n => c * (n + 1))
    (polynomiallyBounded_iff_le.mpr ⟨c, 1, fun _ => by simp⟩) ?_
  intro p Store oracle s
  simp only [coe_encBits, Prod.map_id, PMF.map_id]
  have hrun := ht p.1 p.2 _ _ _ (ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op word => ProbOracleComp.query (op, word))
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle)
    (PMF.uniformOfFintype Bool)
    (fun _ => by simp only [ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform]) s
  refine ⟨?_, ?_⟩
  · rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
    exact hrun.1.symm
  · intro final hfinal
    rw [ProbOracleComp.runWith_eq_run_interpret] at hfinal
    exact hrun.2 final hfinal

/-- Running `machine.runOracle fuel input` under any stateful handler equals pre-sampling `fuel`
uniform coins and running `machine.runCoins` under the same handler. -/
theorem runOracle_eq_bind_runCoins {k : ℕ} {Control Operation OracleState : Type}
    [DecidableEq Operation] (machine : MultiTapePTM k Bool Control Operation)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool))
    (fuel : ℕ) (input : List Bool) (s : OracleState) :
    ProbOracleComp.runWith oracle (machine.runOracle fuel input) s =
      (BitString.uniformList fuel).bind (fun coins =>
        ProbOracleComp.runWith oracle
          (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins input) s) := by
  have hc := machine.run_interpret_runConfigFrom_eq_coins
    (ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op word => ProbOracleComp.query (op, word))
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle)
    (fun _ => by simp only [ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform])
    fuel (machine.initialConfig input) s
  have hout := congrArg (PMF.map (fun result => (result.1.tapes.output, result.2))) hc
  simpa only [ProbOracleComp.runWith_eq_run_interpret, MultiTapePTM.runOracle, MultiTapePTM.run,
    MultiTapePTM.runFrom, runCoins, runFromCoins, interp_norm, pmf_norm] using hout

end Turing.MultiTapePTM

namespace Cslib.Probability

open Turing Turing.MultiTapeTM Turing.MultiTapePTM

/-- Every certified oracle-PPT program has an efficient saved-coin realization. The coin tape has
polynomial length in the original encoded input. Replay fixes one coin per native instruction and
performs only the original external requests; averaging retains both output and handler state. -/
theorem IsOraclePPTOn.exists_savedCoins {Operation α β : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp Operation β} (h : IsOraclePPTOn input output program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Operation) (c d : ℕ),
      IsOraclePPTOn (encProd encBits encBits) encBits
        (fun p : List Bool × List Bool =>
          machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2) ∧
      ∀ a (Store : Type) (oracle : Operation × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (output <$> program a) s =
          (BitString.uniformList (c * ((input a).length + 1) ^ d)).bind (fun coins =>
            ProbOracleComp.runWith oracle
                (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins (input a))
                s) := by
  have hops : Finite Operation := h.finite_operations
  obtain ⟨k, Control, hfinite, machine, c, d, hrun⟩ := h.exists_halting_polyClock
  let := hops
  let := hfinite
  refine ⟨k, Control, inferInstance, machine, c, d, machine.isOraclePPTOn_runCoins, ?_⟩
  intro a Store oracle s
  rw [ProbOracleComp.runWith_map, (hrun a Store oracle s).1]
  exact machine.runOracle_eq_bind_runCoins oracle (c * ((input a).length + 1) ^ d) (input a) s

end Cslib.Probability
