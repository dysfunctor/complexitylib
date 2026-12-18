/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.OutputToTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PolynomialClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# Halting realizations of clocked oracle runs

Cutting a finite oracle machine off after a number of steps that can be computed from the input is
itself a halting oracle program: compute the clock in unary on a work tape, then run the machine
while consuming it. The clock may grow faster than any polynomial, for instance as `2 ^ n` on the
input `1 ^ n`. For polynomial clocks on raw words, see
`Cslib.Probability.IsOraclePPTOn.runOracle_of_clock`.

## Main results

* `Cslib.Probability.exists_computesOracleInTimeOn_runOracle`: a run cut off at a clock computable
  in unary within time `t` halts within time `O(t + clock)`, against every stateful oracle.
-/

public section

namespace Cslib.Probability

open Turing Turing.MultiTapeTM

/-- **A clocked run is a halting program.** Let `clock a` be computable in unary from the encoded
instance within time `O(t a)`. Then the run of a finite oracle machine for `clock a` steps on
`input a` is realized, for a constant `c`, by a machine that halts within `c (t a + clock a + 1)`
steps on every supported execution against every stateful oracle. -/
theorem exists_computesOracleInTimeOn_runOracle {Operation α : Type} [DecidableEq Operation]
    [Finite Operation] {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Operation) {input : α ↪ List Bool}
    {clock t s : α → ℕ} (hclock : ComputableInOWithOutput clock input encUnary t s) :
    ∃ c, ComputesOracleInTimeOn input encBits (fun a => c * (t a + clock a + 1))
      (fun a => machine.runOracle (clock a) (input a)) := by
  obtain ⟨c, ⟨r, State, _, tm, htm⟩, -⟩ := Internal.NormalForm.inO hclock
  -- the clock is written on the last work tape
  have hprepare (a : α) : tm.outputToWord.runFrom (tm.outputToWord.initCfg (input a))
      (c * (t a + 1) + clock a + 2) =
        wordsCfg (input a) none (Function.update (fun _ => []) (Fin.last r)
          (List.replicate (clock a) true)) [] := by
    obtain ⟨_, _, hrun, ⟨rfl, rfl⟩, _⟩ := transformsTapes_iff_runFrom.mp (htm a).outputToWord
      (input a) (fun _ => []) [] ⟨rfl, rfl⟩
    simpa only [initCfg_eq_wordsCfg, encUnary_apply, List.length_replicate, List.append_nil]
      using hrun
  refine ⟨c + 3, inferInstance, _, _, inferInstance,
    MultiTapePTM.PolynomialClock.compile machine tm.outputToWord, fun a OracleState oracle s => ?_⟩
  let padding := (c + 3) * (t a + clock a + 1) - (c * (t a + 1) + 3 * clock a + 3)
  have htime : c * (t a + 1) + clock a + 2 + (2 * clock a + 1 + padding) =
      (c + 3) * (t a + clock a + 1) := by
    have : c * (t a + 1) + 3 * clock a + 3 ≤ (c + 3) * (t a + clock a + 1) := by
      nlinarith [Nat.zero_le (c * clock a), Nat.zero_le (t a)]
    omega
  have hrun : ProbOracleComp.runWith oracle
      ((MultiTapePTM.PolynomialClock.compile machine tm.outputToWord).runOracleConfigFrom
        ((c + 3) * (t a + clock a + 1))
        ((MultiTapePTM.PolynomialClock.compile machine tm.outputToWord).initialConfig (input a)))
        s =
      (ProbOracleComp.runWith oracle
        (machine.runOracleConfigFrom (clock a) (machine.initialConfig (input a))) s).map
        (fun result => (MultiTapePTM.PolynomialClock.finish result.1 (clock a), result.2)) := by
    simp only [ProbOracleComp.runWith_eq_run_interpret, ← htime]
    exact MultiTapePTM.PolynomialClock.run_interpret_compile machine tm.outputToWord _ _ _ _
      (ProbOracleComp.run_interpret_sample oracle (ProbComp.uniform Bool)) (input a) (clock a)
      _ padding s (hprepare a)
  refine ⟨?_, fun final hfinal => ?_⟩
  · simp only [MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map, hrun, PMF.map_comp,
      coe_encBits, Prod.map_comp_map, Function.id_comp, Function.comp_id]
    rfl
  · rw [hrun] at hfinal
    obtain ⟨result, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hfinal
    rfl

end Cslib.Probability
