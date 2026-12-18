/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Parity

/-!
# XOR of independent copies of a Boolean function

The inputs are consecutive disjoint blocks. Both hardness amplification and exact
multiplicative complexity use this same operation.

## Main definitions

* `Cslib.Circuits.Boolean.xorPower`: the `k`-fold XOR `f^{⊕k}` of a Boolean function on `k`
  disjoint blocks.

## Main results

* `Cslib.Circuits.Boolean.xorPower_apply`: evaluates `xorPower f k` as the sum over blocks in
  the Boolean ring `Bool`.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

variable {n : ℕ}

/-- The `k`-fold XOR `f^{⊕k}` of a Boolean function `f` on `n` bits: on `k` blocks of `n` bits
(`Cslib.BitString.block`), the parity of the values of `f` on the blocks. -/
def xorPower (f : BooleanFunction n) (k : ℕ) : BooleanFunction (k * n) :=
  fun x => parity k fun i => f (BitString.block x i)

/-- The `k`-fold XOR is the sum of the values on the blocks in the Boolean ring `Bool`. -/
theorem xorPower_apply (f : BooleanFunction n) (k : ℕ) (x : BitString (k * n)) :
    xorPower f k x = ∑ i, f (BitString.block x i) :=
  parityOn_eq_sum _ _

end Cslib.Circuits.Boolean
