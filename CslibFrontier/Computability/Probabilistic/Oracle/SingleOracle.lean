/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.SingleOracle

/-!
# Routing a single-channel oracle program

Route every query of a single-channel function-oracle program to one named channel, preserving the
complete stateful interaction and its strict polynomial-time realization.

## Main definitions

* `Cslib.Probability.FunctionOracleComp.singleOracle`: route queries to a selected channel.

## Main results

* `Cslib.Probability.FunctionOracleComp.run_interpret_singleOracle`: interpretation after routing.
* `Cslib.Probability.IsOraclePPTOn.singleOracle`: routing preserves strict oracle PPT.
-/

@[expose] public section

namespace Cslib.Probability

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

variable {ι α β : Type}

/-- Route all function-oracle queries of a single-channel program to channel `i₀ : ι`. -/
def FunctionOracleComp.singleOracle (i₀ : ι) (p : FunctionOracleComp Unit α) :
    FunctionOracleComp ι α :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun n => OracleComp.query
        (spec := probOracleSpec (fun _ : ι × List Bool => List Bool)) (Sum.inl n))
      (fun q : Unit × List Bool =>
        ProbOracleComp.query (spec := fun _ : ι × List Bool => List Bool) (i₀, q.2)))
    p

theorem FunctionOracleComp.singleOracle_map (i₀ : ι) (f : α → β) (p : FunctionOracleComp Unit α) :
    FunctionOracleComp.singleOracle i₀ (f <$> p) = f <$> FunctionOracleComp.singleOracle i₀ p :=
  OracleComp.interpret_map _ _ _

/-- Interpreting `FunctionOracleComp.singleOracle i₀ p` against `oracle` is equivalent to
interpreting `p` against `fun q => oracle (i₀, q.2)`. -/
theorem FunctionOracleComp.run_interpret_singleOracle {State : Type} (i₀ : ι)
    (oracle : ι × List Bool → StateT State PMF (List Bool)) (p : FunctionOracleComp Unit α)
    (s : State) :
    ProbOracleComp.runWith oracle (FunctionOracleComp.singleOracle i₀ p) s =
    ProbOracleComp.runWith (fun q : Unit × List Bool => oracle (i₀, q.2)) p s := by
  rw [FunctionOracleComp.singleOracle, ProbOracleComp.runWith_eq_run_interpret,
    ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_interpret]
  congr 2 with q : 1
  cases q <;> simp only [OracleComp.sumHandler, ProbOracleComp.query, OracleComp.interpret_query]

/-- Routing a strict oracle-PPT single-channel program to channel `i₀ : ι` preserves
`IsOraclePPTOn`. -/
theorem IsOraclePPTOn.singleOracle [DecidableEq ι] [Finite ι] (i₀ : ι)
    {input : α ↪ List Bool} {output : β ↪ List Bool} {program : α → FunctionOracleComp Unit β}
    (h : IsOraclePPTOn input output program) :
    IsOraclePPTOn input output (fun a => FunctionOracleComp.singleOracle i₀ (program a)) := by
  obtain ⟨k, Control, hfinite, machine, c, d, h⟩ := h.exists_halting_polyClock
  refine IsOraclePPTOn.of_polyClock (machine.singleOracle i₀) c d fun a State oracle s => ?_
  rw [← ProbOracleComp.runWith_map, ← FunctionOracleComp.singleOracle_map,
    FunctionOracleComp.run_interpret_singleOracle, MultiTapePTM.runOracle_singleOracle,
    ← FunctionOracleComp.singleOracle, FunctionOracleComp.run_interpret_singleOracle,
    ProbOracleComp.runWith_map]
  exact (h a State (fun q => oracle (i₀, q.2)) s).1

end Cslib.Probability
