/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.OracleBatchLowerBound.QueryTree
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.OracleBatchLowerBound.FiniteBound
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.OracleBatchLowerBound.Tradeoff
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.OracleBatchLowerBound.PermOracleCircuit

/-!
# Black-box multi-instance permutation-inversion lower bound

Umbrella module re-exporting the unconditional black-box lower bound for batched permutation
inversion `(π^[N! - 1](y₁), …, π^[N! - 1](yₖ)) = (π⁻¹(y₁), …, π⁻¹(yₖ))` in the non-uniform oracle
model (extending Yao's 1990 and De–Trevisan–Tulsiani's 2010 compression argument to `k`-instance
batches), together with its asymptotic advice–query tradeoff and zero-log-loss lower bound for
De Morgan circuits augmented with black-box `n`-to-`n` permutation oracle gates.

The development is organized into four submodules, all re-exported here:

* `CslibFrontier.Computability.Circuit.Boolean.Iteration.OracleBatchLowerBound.QueryTree`:
  re-exports `Cslib.QueryTree` and provides the bitwise-complement involution `bitFlipPerm`
  together with the factorial-iteration identities `perm_iterate_factorial_sub_one` and
  `perm_bitString_iterate_factorial_sub_one`.
* `CslibFrontier.Computability.Circuit.Boolean.Iteration.OracleBatchLowerBound.FiniteBound`:
  the prefix-free multi-batch compression codec, cross-batch double counting, and the exact finite
  lower bound `oracle_batch_inversion_finite_lower_bound`.
* `CslibFrontier.Computability.Circuit.Boolean.Iteration.OracleBatchLowerBound.Tradeoff`:
  the large-`n` regime bounds `LargeEpsBounds` / `large_n_bounds_of_eps` and the asymptotic
  advice–query tradeoff `oracle_batch_inversion_tradeoff`.
* `CslibFrontier.Computability.Circuit.Boolean.Iteration.OracleBatchLowerBound.PermOracleCircuit`:
  topologically ordered De Morgan + permutation-oracle circuits (`OracleStep`, `OracleProgram`,
  `PermOracleCircuit`), the wire lower bound `permOracleCircuit_wires_ge_mul`, and the
  zero-log-loss weighted-cost lower bound `permOracleCircuit_batch_inversion_lower_bound`.

## Implementation notes

Keeping `OracleBatchLowerBound.lean` as a pure umbrella preserves existing imports while allowing
each proof stage (query trees, finite compression, asymptotic balancing, and circuit compilation)
to be read and checked independently with minimal imports.
-/
