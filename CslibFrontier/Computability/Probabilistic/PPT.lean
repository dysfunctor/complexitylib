/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Tactic.TypeStar

/-!
# Uniform strict probabilistic polynomial time

`IsPPTOn input output program` is the `Operation = Empty` specialization of `IsOraclePPTOn`:
one finite-control fair-coin machine with no oracle channels realizes the encoded result
distribution under a uniform polynomially bounded clock, halting (`final.tapes.state = none`) on
every supported execution within that clock. The machine and clock are fixed before quantifying
over inputs. Only fair bits are supplied to the machine, so arbitrary Lean computation, nonuniform
advice, and arbitrary distribution samplers are not free operations.

Requiring halting gives direct clock monotonicity (`IsPPTOn.exists_halting_polyClock`), while
`IsPPTOn.of_polyClock` compiles any raw polynomial-clocked finite machine into a halting witness
through `Turing.MultiTapePTM.exists_polynomialClock`. `PPT.Clock` additionally yields a machine
that halts on every raw input word, including words outside the declared input encoding. In
particular, this definition does not certify exact uniform sampling from every finite type.

The public input and output encodings reuse the tidy calculus. A deterministic certificate lifts
directly to `IsPPTOn` without another deterministic computability predicate. `PPT.Composition`
certifies monadic `bind`, deterministic preprocessing and postprocessing. `PPT.Capture` permits
captured inputs and efficient conditionals. `Adaptive` certifies bounded probabilistic loops from
supported state-size invariants. `Tactic.PPT` automates the closed program rules and constant-growth
loops; oracle PPT requires further certified constructions.

Adapted from the cslib `crypto` branch's Computability/Probabilistic/PPT.lean at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`. The witness uses the common machine and any finite
control type, instead of imposing a separate `Fin` presentation. The deterministic lift uses its
plain halting/output contract directly; no clean-machine premise is added.

## Main definitions

* `Cslib.Probability.IsPPTOn`: uniform strict PPT on encoded types, as the `Operation = Empty`
  specialization of `IsOraclePPTOn`.

## Main results

* `Cslib.Probability.IsPPTOn.of_halting_clock`, `Cslib.Probability.IsPPTOn.of_polyClock`:
  construct closed strict PPT certificates from halting or raw polynomial-clocked machines.
* `Cslib.Probability.IsPPTOn.exists_halting_polyClock`: extract a halting finite machine and
  explicit `c * (n + 1) ^ d` clock via direct fuel monotonicity.
* `Turing.MultiTapeTM.ComputableInPolyTime.isPPTOn`: deterministic certificates lift to PPT.
* `Cslib.Probability.IsPPTOn.length_le`: every supported encoded output is polynomially bounded.
-/

public section

namespace Cslib.Probability

/-- Complementing a Boolean program's answer replaces the real probability of `true` by its
complement. -/
theorem _root_.Cslib.ProbComp.probability_not (program : ProbComp Bool) :
    (ProbComp.eval (Bool.not <$> program) true).toReal =
      1 - (ProbComp.eval program true).toReal := by
  rw [ProbComp.eval_map]
  simpa [PMF.map_apply] using
    PMF.toReal_false_eq_one_sub (ProbComp.eval program)

variable {α β : Type*} {input : α ↪ List Bool} {output : β ↪ List Bool}
  {program program' : α → ProbComp β}

/-- One finite fair-coin machine and a polynomially bounded clock realize `program`, halting on
every supported execution within the clock. This is the `Operation = Empty` specialization of
`IsOraclePPTOn`. -/
@[fun_prop]
def IsPPTOn {α β : Type*} (input : α ↪ List Bool) (output : β ↪ List Bool)
    (program : α → ProbComp β) : Prop :=
  IsOraclePPTOn (Operation := Empty) input output (fun a => ProbOracleComp.sample (program a))

/-- Closed strict PPT is the `Operation = Empty` specialization of strict oracle PPT. -/
theorem isPPTOn_iff_isOraclePPTOn_empty :
    IsPPTOn input output program ↔
      IsOraclePPTOn (Operation := Empty) input output
        (fun a => ProbOracleComp.sample (program a)) :=
  Iff.rfl

/-- A finite fair-coin machine with a polynomially bounded clock that halts on every supported
execution yields a closed strict PPT certificate. -/
theorem IsPPTOn.of_halting_clock {k : ℕ} {State : Type} [Finite State]
    (machine : Turing.MultiTapePTM k Bool State) {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t)
    (hout : ∀ a, (ProbComp.eval (program a)).map output =
      ProbComp.eval (machine.runClosed (t (input a).length) (input a)))
    (hhalt : ∀ a, ∀ final ∈ (ProbComp.eval
        (machine.runClosedConfigFrom (t (input a).length)
          (machine.initialConfig (input a)))).support,
      final.tapes.state = none) :
    IsPPTOn input output program := by
  refine IsOraclePPTOn.of_halting_clock (Operation := Empty) machine ht
    fun a OracleState oracle s => ?_
  refine ⟨?_, ?_⟩
  · rw [ProbOracleComp.runWith_sample, PMF.map_comp,
      Turing.MultiTapePTM.runOracle_eq_sample_runClosed, ProbOracleComp.runWith_sample,
      ← hout a, PMF.map_comp]
    rfl
  · intro final hfinal
    rw [Turing.MultiTapePTM.runOracleConfigFrom_empty, ProbOracleComp.runWith_sample] at hfinal
    obtain ⟨cfg, hcfg, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hfinal
    exact hhalt a cfg hcfg

/-- A finite fair-coin machine under a raw polynomial clock `c * (n + 1) ^ d` yields a closed
strict PPT certificate, without requiring the source machine itself to halt at the cutoff. -/
theorem IsPPTOn.of_polyClock {k : ℕ} {State : Type} [Finite State]
    (machine : Turing.MultiTapePTM k Bool State) (c d : ℕ)
    (hout : ∀ a, (ProbComp.eval (program a)).map output =
      ProbComp.eval (machine.runClosed (c * ((input a).length + 1) ^ d) (input a))) :
    IsPPTOn input output program :=
  IsOraclePPTOn.of_polyClock (Operation := Empty) machine c d fun a _ _ _ => by
    rw [ProbOracleComp.runWith_sample, PMF.map_comp,
      Turing.MultiTapePTM.runOracle_eq_sample_runClosed, ProbOracleComp.runWith_sample,
      ← hout a, PMF.map_comp]
    rfl

/-- Extract a finite fair-coin machine and explicit polynomial clock `(c, d)` realizing `program`
and halting on every supported encoded-input execution, using direct clock monotonicity. -/
theorem IsPPTOn.exists_halting_polyClock (h : IsPPTOn input output program) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : Turing.MultiTapePTM k Bool State)
      (c d : ℕ), ∀ a,
      (ProbComp.eval (program a)).map output =
        ProbComp.eval (machine.runClosed (c * ((input a).length + 1) ^ d) (input a)) ∧
      ∀ final ∈ (ProbComp.eval
          (machine.runClosedConfigFrom (c * ((input a).length + 1) ^ d)
            (machine.initialConfig (input a)))).support,
        final.tapes.state = none := by
  obtain ⟨k, State, hfinite, machine, c, d, hrun⟩ :=
    IsOraclePPTOn.exists_halting_polyClock h
  refine ⟨k, State, hfinite, machine, c, d, fun a => ?_⟩
  obtain ⟨hout, hhalt⟩ := hrun a Unit (fun q => q.1.elim) ()
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (PMF.map Prod.fst) hout
    rw [ProbOracleComp.runWith_sample, Turing.MultiTapePTM.runOracle_eq_sample_runClosed,
      ProbOracleComp.runWith_sample, PMF.map_comp, PMF.map_comp, PMF.map_comp] at h1
    change PMF.map output (ProbComp.eval (program a)) =
      PMF.map id (ProbComp.eval (machine.runClosed (c * ((input a).length + 1) ^ d) (input a)))
      at h1
    simpa only [PMF.map_id] using h1
  · intro final hfinal
    apply hhalt (final, ())
    rw [Turing.MultiTapePTM.runOracleConfigFrom_empty, ProbOracleComp.runWith_sample]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨final, hfinal, rfl⟩

/-- Re-indexing inputs and re-encoding outputs along equal encoded words and equal encoded output
distributions preserves `IsPPTOn` with the same machine and clock. -/
theorem IsPPTOn.congr_enc {α' β' : Type*} {input' : α' ↪ List Bool} {output' : β' ↪ List Bool}
    {program' : α' → ProbComp β'} (h : IsPPTOn input output program) (f : α' → α)
    (hinput : ∀ a', input' a' = input (f a'))
    (houtput : ∀ a', (ProbComp.eval (program' a')).map output' =
      (ProbComp.eval (program (f a'))).map output) :
    IsPPTOn input' output' program' :=
  IsOraclePPTOn.congr_enc h f hinput fun a' _ _ s => by
    simp only [ProbOracleComp.runWith_sample, PMF.map_comp]
    change PMF.map ((·, s) ∘ output') (ProbComp.eval (program' a')) =
      PMF.map ((·, s) ∘ output) (ProbComp.eval (program (f a')))
    rw [← PMF.map_comp, ← PMF.map_comp, houtput a']

/-- Distributional equality reuses the same finite machine and clock. -/
theorem IsPPTOn.congr (h : IsPPTOn input output program)
    (heq : ∀ a, ProbComp.eval (program a) = ProbComp.eval (program' a)) :
    IsPPTOn input output program' :=
  h.congr_enc id (fun _ => rfl) fun a => congrArg (PMF.map output) (heq a).symm

/-- A typed certificate bounds the encoded length of every supported result. -/
theorem IsPPTOn.length_le (h : IsPPTOn input output program) :
    ∃ c d : ℕ, ∀ a result, result ∈ (ProbComp.eval (program a)).support →
      (output result).length ≤ c * ((input a).length + 1) ^ d := by
  obtain ⟨c, d, hlen⟩ := IsOraclePPTOn.length_le h
  refine ⟨c, d, fun a result hresult => hlen a Unit (fun q => q.1.elim) () () result ?_⟩
  rw [ProbOracleComp.runWith_sample]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨result, hresult, rfl⟩

/-- A program returning its declared encoding has the same machine-level contract.
`β` stays in `Type` because `output <$> program a` uses homogeneous `Functor.map` into
`List Bool : Type`. -/
theorem isPPTOn_iff_encoded {β : Type} {output : β ↪ List Bool} {program : α → ProbComp β} :
    IsPPTOn input output program ↔
      IsPPTOn input Turing.MultiTapeTM.encBits (fun a => output <$> program a) := by
  simpa only [IsPPTOn, ProbOracleComp.sample_map] using
    IsOraclePPTOn.iff_encoded (Operation := Empty) (input := input) (output := output)
      (program := fun a => ProbOracleComp.sample (program a))

end Cslib.Probability

/-- A plain deterministic polynomial-time certificate gives a fair-coin machine that ignores
its sampled bits, with the same encoded result distribution. -/
@[fun_prop]
theorem Turing.MultiTapeTM.ComputableInPolyTime.isPPTOn {α β : Type*}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {f : α → β}
    (h : ComputableInPolyTime f input output) :
    Cslib.Probability.IsPPTOn input output (fun a => pure (f a)) :=
  h.isOraclePPTOn (Operation := Empty)

attribute [irreducible] Cslib.Probability.IsPPTOn
