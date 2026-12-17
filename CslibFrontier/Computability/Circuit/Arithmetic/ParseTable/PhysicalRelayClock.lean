/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalCoefficientSize
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalCoefficient
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock

/-!
# The actual physical coefficient relay within its private budget

The four bit buffers and scratch addresses fit the prescribed border word.
At a relay the verified private scan computes the tensor entry of the fixed
larger coefficient network, using a number of native ticks linear in one port.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM RegisterTrace RegisterTrace.Compiler Butterfly LinkerWords

private theorem half_exp (j : ℕ) (hj : 50 ≤ j) : 4096 * (2 * j + 7) ^ 3 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    calc
      _ ≤ 4096 * (2 * j + 7) ^ 3 * 2 := by
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hj
        ring_nf
        omega
      _ ≤ _ := Nat.mul_le_mul_right _ ih

private theorem buffers_fit {D w low d : ℕ} (hw : 115 ≤ w) (hl : 2 * low ≤ w)
    (hd : d ≤ w + 1) (bound : D ≤ 256 * 2 ^ low * (w + 6) ^ 3) : Fits w (8 * D + 2 * d) := by
  let A := 2 ^ low * (w + 6) ^ 3
  have extra : 0 < A := by dsimp [A]; positivity
  have dw : d ≤ A := calc
    d ≤ w + 1 := hd
    _ ≤ w + 6 := by omega
    _ ≤ (w + 6) ^ 3 := le_self_pow₀ (by omega) (by decide)
    _ ≤ A := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos low)
  have hD : D ≤ 256 * A := by simpa only [A, Nat.mul_assoc] using bound
  have exp : 4096 * A ≤ 2 ^ w := calc
    _ = 2 ^ low * (4096 * (w + 6) ^ 3) := by dsimp [A]; ring
    _ ≤ 2 ^ low * (4096 * (2 * (w / 2) + 7) ^ 3) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
    _ ≤ 2 ^ low * 2 ^ (w / 2) := Nat.mul_le_mul_left _ (half_exp _ (by omega))
    _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); omega
  change 8 * D + 2 * d < 2 ^ w
  omega

/-- Number of scalar bit offsets on one port is exactly the checked physical port dimension. -/
theorem clock_slot_count (h low r k w : ℕ) :
    Fintype.card (Clock.Port h low r k w) =
      (SlotDirection.cells h low + h) * (Clock.tickWidth r k w +
        ((w + 1 + (h + low)) + Memory.fields (w + 1) w)) := by
  rw [Neighbors.card_slot]
  rfl

private theorem bucket_le_rpow {n : ℕ} (hn : 0 < n) :
    ((2 ^ (n.log2 / 20) : ℕ) : ℝ) ≤ (n : ℝ) ^ (20 : ℝ)⁻¹ := by
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)).mpr
  rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact_mod_cast (calc
    (2 ^ (n.log2 / 20)) ^ 20 = 2 ^ (n.log2 / 20 * 20) := (pow_mul ..).symm
    _ ≤ 2 ^ n.log2 := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ n := Nat.log2_self_le hn.ne')

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
