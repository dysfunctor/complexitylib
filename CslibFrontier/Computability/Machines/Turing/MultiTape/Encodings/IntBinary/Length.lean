/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary

/-!
# Length bounds for binary signed integers

The signed-binary code of an integer whose magnitude is below `2ˢ` has length at most `s + 1`.
The other bounds follow from it.

## Main results

* `Turing.MultiTapeTM.length_encIntBin_le_of_abs_lt`: `|z| < 2ˢ` gives length at most `s + 1`.
* `Turing.MultiTapeTM.length_encIntBin_le_of_natAbs_le`: `|z| ≤ 2ᵉ` gives length at most `e + 2`.
-/

public section

namespace Turing.MultiTapeTM

/-- An integer below `2ˢ` in absolute value has a signed-binary code of length at most `s + 1`. -/
theorem length_encIntBin_le_of_abs_lt {z : ℤ} {s : ℕ} (h : |z| < 2 ^ s) :
    (encIntBin z).length ≤ s + 1 := by
  rw [length_encIntBin]
  have : z.natAbs < 2 ^ s := by
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  exact Nat.add_le_add_right (Nat.size_le.2 this) 1

/-- An integer of magnitude at most `2ᵉ` has a signed-binary code of length at most `e + 2`. -/
theorem length_encIntBin_le_of_natAbs_le {z : ℤ} {e : ℕ} (hz : z.natAbs ≤ 2 ^ e) :
    (encIntBin z).length ≤ e + 2 :=
  length_encIntBin_le_of_abs_lt (s := e + 1) (by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hz.trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self e)))

end Turing.MultiTapeTM
