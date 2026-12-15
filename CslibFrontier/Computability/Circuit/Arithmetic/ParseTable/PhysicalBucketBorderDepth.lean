/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketCallbackGeometry
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketBorderClock

/-!
# Compressor depth at the border clock

Use the rounded bucket size and the manuscript's positive logarithmic depth.
A reciprocal integer depth coefficient suffices for both the physical lane
budget and the fourth-power bound on the common block amplification.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14(2)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Filter Real

/-- Choose a fixed reciprocal integer coefficient for the rounded logarithmic
depth with arbitrary amplification multiplier `mult ≥ 1`. The accumulated
amplification to the `mult * depth` power fits in one bucket, and the consumed
lane bits plus the bucket bits fit in the initial clock. -/
theorem exists_border_compressor_depth_mul (amplification lanes mult : ℕ) (hMult : 0 < mult) :
    ∃ (divisor : ℕ), 0 < divisor ∧ ∀ᶠ n : ℕ in atTop,
      let low := n.log2 / 20
      let depth := ⌈logb 2 (n : ℝ) / (divisor : ℝ)⌉₊
      0 < depth ∧ amplification ^ (mult * depth) ≤ 2 ^ low ∧
        depth * lanes + low ≤ n.log2 ∧ (n : ℝ) ^ (divisor : ℝ)⁻¹ ≤ (2 : ℝ) ^ depth := by
  let scale := max 1 (max (Nat.clog 2 amplification) lanes)
  let divisor := 40 * mult * scale
  have hScale : 1 ≤ scale := le_max_left ..
  have hDivisor : 0 < divisor := Nat.mul_pos (Nat.mul_pos (by decide) hMult) (by omega)
  refine ⟨divisor, hDivisor, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ divisor)] with n large
  intro low depth
  have hn : 2 ≤ n := (calc
    2 = 2 ^ (1 : ℕ) := by decide
    _ ≤ 2 ^ divisor := Nat.pow_le_pow_right (by decide) hDivisor).trans large
  have hl : divisor ≤ n.log2 := (Nat.le_log2 (by omega)).mpr large
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hqR : (0 : ℝ) < divisor := by exact_mod_cast hDivisor
  have logUpper : logb 2 (n : ℝ) < ((n.log2 + 1 : ℕ) : ℝ) := by
    apply (logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hnR).mpr
    rw [rpow_natCast]
    exact_mod_cast Nat.lt_log2_self (n := n)
  have upper : n.log2 + 1 ≤ (n.log2 / divisor + 1) * divisor := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n.log2 / divisor) divisor]
    have rem := Nat.mod_lt n.log2 hDivisor
    have eq := Nat.mod_add_div n.log2 divisor
    omega
  have hDepth : depth ≤ n.log2 / divisor + 1 :=
    Nat.ceil_le.mpr ((div_le_iff₀ hqR).mpr (logUpper.le.trans (by exact_mod_cast upper)))
  have hProduct : 40 * mult * (scale * depth) ≤ 2 * n.log2 := calc
    _ = depth * divisor := by dsimp [divisor]; ring
    _ ≤ (n.log2 / divisor + 1) * divisor := Nat.mul_le_mul_right _ hDepth
    _ ≤ n.log2 + divisor := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    _ ≤ _ := by omega
  have half : 20 * mult * (scale * depth) ≤ n.log2 := by
    have : 2 * (20 * mult * (scale * depth)) = 40 * mult * (scale * depth) := by ring
    omega
  have exponent : scale * (mult * depth) ≤ low := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mpr
    calc
      _ = 20 * mult * (scale * depth) := by ring
      _ ≤ _ := half
  have hBase : amplification ≤ 2 ^ scale :=
    (Nat.le_pow_clog (b := 2) (by decide) amplification).trans
      (Nat.pow_le_pow_right (by decide) ((le_max_left ..).trans (le_max_right ..)))
  have hLanes : depth * lanes ≤ scale * depth :=
    (Nat.mul_le_mul_left _ ((le_max_right ..).trans (le_max_right ..))).trans_eq (Nat.mul_comm ..)
  have hMultLe : scale * depth ≤ scale * (mult * depth) :=
    Nat.mul_le_mul_left scale (Nat.le_mul_of_pos_left depth hMult)
  refine ⟨Nat.ceil_pos.mpr (div_pos (logb_pos (by norm_num) (by exact_mod_cast hn)) hqR), ?_,
    by dsimp only [low]; omega, ?_⟩
  · calc
      _ ≤ (2 ^ scale) ^ (mult * depth) := Nat.pow_le_pow_left hBase _
      _ = 2 ^ (scale * (mult * depth)) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) exponent
  · calc
      _ = (2 : ℝ) ^ (logb 2 (n : ℝ) / divisor) := by
        rw [div_eq_mul_inv, rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          rpow_logb (by norm_num) (by norm_num) hnR]
      _ ≤ (2 : ℝ) ^ (depth : ℝ) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = _ := rpow_natCast _ _

/-- Choose a fixed reciprocal integer coefficient for the rounded logarithmic
depth. The accumulated amplification to the fourth power fits in one bucket,
and the consumed lane bits plus the bucket bits fit in the initial clock. -/
theorem exists_border_compressor_depth (amplification lanes : ℕ) :
    ∃ (divisor : ℕ), 0 < divisor ∧ ∀ᶠ n : ℕ in atTop,
      let low := n.log2 / 20
      let depth := ⌈logb 2 (n : ℝ) / (divisor : ℝ)⌉₊
      0 < depth ∧ amplification ^ (4 * depth) ≤ 2 ^ low ∧
        depth * lanes + low ≤ n.log2 ∧ (n : ℝ) ^ (divisor : ℝ)⁻¹ ≤ (2 : ℝ) ^ depth :=
  exists_border_compressor_depth_mul amplification lanes 4 (by decide)

/-- The exact rounded depth uses only the integer ceiling logarithm and one division. -/
theorem border_depth_eq_clog_div (n divisor : ℕ) (positive : 0 < divisor) :
    ⌈logb 2 (n : ℝ) / (divisor : ℝ)⌉₊ = (Nat.clog 2 n + divisor - 1) / divisor := by
  let depth := ⌈logb 2 (n : ℝ) / (divisor : ℝ)⌉₊
  let top := Nat.clog 2 n
  let round := (top + divisor - 1) / divisor
  have hTop : ⌈logb 2 (n : ℝ)⌉₊ = top := by
    exact natCeil_logb_natCast 2 n
  have hDivisor : (0 : ℝ) < divisor := by exact_mod_cast positive
  have hFloor : top ≤ round * divisor := by
    have rem := Nat.mod_lt (top + divisor - 1) positive
    have decomp := Nat.mod_add_div (top + divisor - 1) divisor
    change top ≤ ((top + divisor - 1) / divisor) * divisor
    rw [Nat.mul_comm]
    omega
  apply Nat.le_antisymm
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hDivisor).mpr
    have hLog : logb 2 (n : ℝ) ≤ top := hTop ▸ Nat.le_ceil _
    exact hLog.trans (by exact_mod_cast hFloor)
  · have hCeil : logb 2 (n : ℝ) ≤ (depth : ℝ) * divisor :=
      (div_le_iff₀ hDivisor).mp (Nat.le_ceil _)
    have hBound : top ≤ depth * divisor := by
      rw [← hTop]
      exact Nat.ceil_le.mpr (by exact_mod_cast hCeil)
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    change top + divisor - 1 < (depth + 1) * divisor
    rw [Nat.add_mul, Nat.one_mul]
    omega

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
