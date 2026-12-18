/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.QueryTree
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import CslibFrontier.Computability.Circuit.Boolean.Iteration.Permutation

/-!
# Permutation-iteration identities for batched oracle lower bounds

This module re-exports the shared bounded-depth adaptive query tree `Cslib.QueryTree` and provides
the elementary permutation-iteration identities used by the batched permutation-inversion lower
bounds in `OracleBatchLowerBound`.

## Main definitions

* `Cslib.Circuits.Boolean.Iteration.bitFlipPerm`: the bitwise-complement involution `x ↦ !x` on
  `BitString n`.

## Main results

* `Cslib.Circuits.Boolean.Iteration.perm_iterate_factorial_sub_one`: iterating a permutation of
  `Fin N` `N! - 1` times yields its inverse.
* `Cslib.Circuits.Boolean.Iteration.perm_bitString_iterate_factorial_sub_one`: iterating a
  permutation of `BitString n` `(2 ^ n)! - 1` times yields its inverse.

## Implementation notes

Oracle query trees on `Fin N → Fin N` are instances `Cslib.QueryTree (Fin N) (Fin N) α q` of the
shared `Cslib.QueryTree` API in `CslibFrontier.Computability.DecisionTree.QueryTree`. Both
factorial-iteration identities reuse `iterate_factorial_pred_eq_symm`.
-/

public section

namespace Cslib.Circuits.Boolean.Iteration

/-- Iterating a permutation `π` of `Fin N` `N! - 1` times yields its inverse `π.symm`. -/
theorem perm_iterate_factorial_sub_one {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (π : Fin N → Fin N)^[N.factorial - 1] = π.symm := by
  simpa only [Fintype.card_fin] using iterate_factorial_pred_eq_symm π

/-- Iterating a permutation `π` of `BitString n` `(2^n)! - 1` times yields its inverse `π.symm`. -/
theorem perm_bitString_iterate_factorial_sub_one {n : ℕ} (π : Equiv.Perm (BitString n)) :
    (π : BitString n → BitString n)^[(2 ^ n).factorial - 1] = π.symm := by
  simpa only [BitString.card] using iterate_factorial_pred_eq_symm π

/-- Bitwise complement `x ↦ !x` as an involution in `Equiv.Perm (BitString n)`. -/
@[expose] def bitFlipPerm (n : ℕ) : Equiv.Perm (BitString n) where
  toFun x i := !x i
  invFun x i := !x i
  left_inv x := funext fun i => Bool.not_not (x i)
  right_inv x := funext fun i => Bool.not_not (x i)

end Cslib.Circuits.Boolean.Iteration
