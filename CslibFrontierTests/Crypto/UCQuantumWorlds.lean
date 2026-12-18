/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds

/-!
# A hybrid chain of three worlds, with an exact step and an identical-until-bad step

The two queries `false` (plain) and `true` (flagged) each return a bit and lend no wires.

* `constMachine` answers every query with `false`, and keeps no state.
* `flagMachine b` answers the plain query with `false` and the flagged query with `b`, and records
  in its state whether the flagged query was made.
* `flag_run_eq_const`: an exact step by `QMachine.run_eq_of_map`. Forgetting the flag, the flag
  machine answering `false` is the constant machine.
* `flag_advantage_le`: an identical-until-bad step. The flag machines answering `false` and
  `true` differ only after the flagged query, so a program tells them apart with advantage at most
  the probability that the first one ends with its flag set.
* `chain_dist_le`: the hybrid chain `constMachine`, `flagMachine false`, `flagMachine true`.

The last example compares eager and lazy coin sampling at a port that borrows a wire.
-/

public section

namespace CslibFrontierTests.Crypto.UCQuantumWorlds

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

/-- What a call lends: nothing. -/
abbrev Lend : ℕ → Bool → Type := fun _ _ => Empty

/-- The replies: one bit. -/
abbrev Reply : Bool → Type := fun _ => Bool

/-- The machines of the test: no register, closed, exporting the two queries. -/
abbrev TestMachine : Type 1 :=
  QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (Lend 0) Reply

/-- Every query is answered with `false`; there is no state. -/
abbrev constMachine : TestMachine where
  State := Unit
  init := pure ()
  handle _ := fun s => pure (false, s)

/-- The activations of `flagMachine b`: the flagged query is answered with `b` and sets the flag. -/
abbrev flagHandle (b : Bool) : (q : Bool) →
    StateT Bool (ProbOracleComp (QPorts (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty))
      Bool :=
  fun q s => if q then pure (b, true) else pure (false, s)

/-- The plain query is answered with `false`, the flagged one with `b`; the state records whether
the flagged query was made. -/
abbrev flagMachine (b : Bool) : TestMachine where
  State := Bool
  init := pure false
  handle := flagHandle b

/-- A test machine as a world, the same at every security parameter. -/
abbrev world (M : TestMachine) : QWorld Lend Reply where
  O _ := Empty
  wires _ := inferInstanceAs (Wires Empty)
  machine _ := M

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **An exact step**: forgetting the flag, the flag machine answering `false` is the constant
machine, so every program runs against both with the same law. -/
theorem flag_run_eq_const {β : Type} (Z : ProbOracleComp (QPorts WZ (Lend 0) Reply) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (flagMachine false).run Z ρ = constMachine.run Z ρ :=
  QMachine.run_eq_of_map (flagMachine false) constMachine (fun _ => ())
    (by simp [PMF.pure_map]) (fun q s => by cases q <;> exact map_pure _ _) Z ρ

/-- The flag machines answering `false` and `true` are identical until the flag is set. -/
theorem flag_identicalUntilBad :
    QMachine.IdenticalUntilBad (flagHandle false) (flagHandle true) (fun s : Bool => s = true) :=
  QMachine.IdenticalUntilBad.of_eq_or_bad
    (fun q s _ => by
      cases q
      · exact .inl rfl
      · exact .inr ⟨⟨pure (false, ⟨true, rfl⟩), (map_pure _ _).symm⟩,
          ⟨pure (true, ⟨true, rfl⟩), (map_pure _ _).symm⟩⟩)
    (fun q s hs => by
      cases q
      · exact ⟨pure (false, ⟨s, hs⟩), (map_pure _ _).symm⟩
      · exact ⟨pure (false, ⟨true, rfl⟩), (map_pure _ _).symm⟩)
    (fun q s hs => by
      cases q
      · exact ⟨pure (false, ⟨s, hs⟩), (map_pure _ _).symm⟩
      · exact ⟨pure (true, ⟨true, rfl⟩), (map_pure _ _).symm⟩)

/-- **An identical-until-bad step where a flagged query changes the answer**: a program tells the
flag machines answering `false` and `true` apart with advantage at most the probability that the
first one ends with its flag set. -/
theorem flag_advantage_le (Z : ProbOracleComp (QPorts WZ (Lend 0) Reply) Bool)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    Game.advantage ((flagMachine false).run Z ρ) ((flagMachine true).run Z ρ) ≤
      Game.succProbability (((flagMachine false).runState Z ρ).map fun x => decide (x.2 = true)) :=
  QMachine.advantage_run_le_of_identicalUntilBad flag_identicalUntilBad rfl Z ρ

/-- The chain of three worlds. -/
abbrev chain : Fin 3 → QWorld Lend Reply :=
  ![world constMachine, world (flagMachine false), world (flagMachine true)]

/-- **A hybrid chain of three worlds**: the constant world is told from the world answering `true`
to the flagged query at most as well as the flagged query is made against the world answering
`false`. The first step is exact, the second identical until bad. -/
theorem chain_dist_le (Z : QEnvironmentOn Lend Reply) (κ : ℕ) (z : List Bool) :
    (world constMachine).dist (world (flagMachine true)) Z κ z ≤
      Game.succProbability (((flagMachine false).runState (Z κ z) (Z.init κ z)).map
        fun x => decide (x.2 = true)) := by
  have h01 : (world constMachine).dist (world (flagMachine false)) Z κ z = 0 := by
    change Game.advantage (constMachine.run (Z κ z) (Z.init κ z))
      ((flagMachine false).run (Z κ z) (Z.init κ z)) = 0
    rw [flag_run_eq_const]
    exact Game.advantage_self _
  calc (world constMachine).dist (world (flagMachine true)) Z κ z
      ≤ ∑ i : Fin 2, (chain i.castSucc).dist (chain i.succ) Z κ z :=
        QWorld.dist_le_sum Z κ z chain
    _ = (world constMachine).dist (world (flagMachine false)) Z κ z +
          (world (flagMachine false)).dist (world (flagMachine true)) Z κ z := by
        rw [Fin.sum_univ_two]
        rfl
    _ ≤ _ := by
        rw [h01, zero_add]
        exact flag_advantage_le (Z κ z) (Z.init κ z)

/-! ### A coin sampled once, either at setup or on the first call -/

private abbrev CoinMachine :=
  QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (fun _ : Unit => Fin 1) (fun _ => Bool)

private abbrev eager (coin : ProbComp Bool) : CoinMachine where
  State := Bool
  init := coin
  handle _ := fun b => pure (b, b)

private abbrev deferred (coin : ProbComp Bool) : CoinMachine where
  State := Option Bool
  init := pure none
  handle _ := fun
    | some b => pure (b, some b)
    | none => ProbOracleComp.sample coin >>= fun b => pure (b, some b)

/-- Even an adaptive caller lending a wire cannot tell when the private coin was sampled. -/
example (coin : ProbComp Bool)
    (Z : ProbOracleComp (QPorts WZ (fun _ : Unit => Fin 1) (fun _ => Bool)) Bool)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (eager coin).run Z ρ = (deferred coin).run Z ρ := by
  let μ : Option Bool → PMF Bool := fun
    | none => coin.eval
    | some b => PMF.pure b
  refine QMachine.run_eq_of_kernel (eager coin) (deferred coin) (fun _ => True) μ
    (fun q s _ τ oracle t => ?_) (by intros; trivial) ?_ (by intros; trivial) Z ρ
  · cases s <;>
      simp only [eager, deferred, StateT.run, μ, ProbOracleComp.runWith_sample_bind,
        ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
  · simp [eager, deferred, μ]

end CslibFrontierTests.Crypto.UCQuantumWorlds
