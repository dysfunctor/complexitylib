/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
public import CslibFrontier.Crypto.Protocols.UC.Norm.Init
public import CslibFrontier.Languages.Probabilistic.BitString.UniformBits
public import CslibFrontier.Languages.Probabilistic.Memoize
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators

/-!
# Shared Non-Programmable Global Random Oracle Setup (`gRO`)

This module defines the shared non-programmable global random oracle setup `gRO` as a
`GlobalSetup (netSpec (List Bool) (List Bool))`. The oracle is shared through a single read-only
query port at the protocol level and stores an association list `List (List Bool × List Bool)` as
internal state via `Cslib.memoize`.

Only a cache miss draws a fresh uniform `outLen κ`-bit word (`BitString.uniformBits (outLen κ)`);
a cache hit returns the stored value without sampling, including for any arbitrary supplied cache.

## Main definitions

* `Cslib.Crypto.Protocols.UC.gRO`: shared non-programmable global random oracle with list cache.

## Main results

* `Cslib.Crypto.Protocols.UC.gRO_isBounded`: constant per-activation call budget (`1`).
* `Cslib.Crypto.Protocols.UC.closeEval_gRO_handle`: memoized single-step distribution law.
* `Cslib.Crypto.Protocols.UC.gRO_runFrom_query_bind_query`: repeated-query collapse on `gRO`.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (ePrint 2006/432, §2.2.3): single shared instance and direct
  environment access.
* [R. Canetti, *Universally Composable Security*][Canetti2020], §4.1: protocol and experiment
  framework (adapted in this Lean model to call-bounded ports; this module supplies the oracle
  construction and its laws).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Shared non-programmable global random oracle `gRO` -/

/-- Shared non-programmable global random oracle `gRO outLen` on arbitrary bitstring queries
returning uniform `outLen κ`-bit bitstrings via `Cslib.memoize`. The state holds only the lazy
association list `List (List Bool × List Bool)`. -/
def gRO (outLen : ℕ → ℕ) : GlobalSetup (netSpec (List Bool) (List Bool)) := fun κ =>
  { State := List (List Bool × List Bool)
    init := pure []
    handle := fun q cache =>
      ProbOracleComp.sample ((memoize (fun _ => BitString.uniformBits (outLen κ)) q).run cache) }

/-- The initial state of `gRO outLen κ` is the empty cache `[]`. -/
@[simp, scoped grind =, uc_norm]
theorem gRO_init (outLen : ℕ → ℕ) (κ : ℕ) : (gRO outLen κ).init = pure [] := rfl

/-- Evaluating `(gRO outLen κ).run prog` starts from the empty cache `[]`. -/
@[simp, scoped grind =, uc_norm]
theorem gRO_eval_run (outLen : ℕ → ℕ) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) α) :
    ((gRO outLen κ).run prog).eval =
      (Machine.closeEval ((gRO outLen κ).runFrom prog [])).map Prod.fst :=
  Machine.eval_run_of_init_pure (gRO outLen κ) prog rfl

/-- `gRO outLen κ` makes at most `1` call per activation on every cache state. -/
theorem gRO_isBounded (outLen : ℕ → ℕ) (κ : ℕ) : (gRO outLen κ).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q cache => ?_⟩
  dsimp only [gRO, StateT.run]
  exact Machine.isQueryBounded_sample
    (OracleComp.IsCostBounded.memoize _ q cache (BitString.uniformBits_isQueryBounded (outLen κ)))

/-- Closed evaluation of one `gRO outLen κ` activation reduces directly to `Cslib.memoize` over
`BitString.uniformList (outLen κ)`. -/
@[simp, scoped grind =, uc_norm]
theorem closeEval_gRO_handle (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) :
    Machine.closeEval (((gRO outLen κ).handle q).run cache) =
      memoize (fun _ => BitString.uniformList (outLen κ)) q cache := by
  dsimp only [gRO, StateT.run]
  rw [Machine.closeEval_sample, ProbComp.eval_memoize]
  simp only [BitString.eval_uniformBits]

/-- Querying `gRO` twice in sequence at the same key `q` from any `cache` equals making one
query and passing the single sampled digest `(v, v)` to the continuation. -/
theorem gRO_runFrom_query_bind_query (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) {α : Type}
    (cont : List Bool → List Bool → ProbOracleComp (netSpec (List Bool) (List Bool)) α) :
    (gRO outLen κ).runFrom
        (do let v₁ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
            let v₂ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
            cont v₁ v₂) cache =
      (gRO outLen κ).runFrom
        (do let v ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
            cont v v) cache := by
  simp only [Machine.runFrom_bind, Machine.runFrom_query, gRO, StateT.run]
  have h := congrArg
    (fun p => ProbOracleComp.sample (spec := OracleSpec.empty) p >>=
      fun ⟨⟨first, second⟩, cache'⟩ => (gRO outLen κ).runFrom (cont first second) cache')
    (memoize_repeat (fun _ => BitString.uniformBits (outLen κ)) q cache)
  simpa only [ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind,
    gRO, StateT.run] using h

end Cslib.Crypto.Protocols.UC
