/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Williams
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WilliamsSeparation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming

/-! Clients of Williams's square-root-space simulation and time–space separation corollaries. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Williams

open Cslib.Complexity Filter
open _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapePTM.BlockComputation
open Cslib.TreeEval.Ary.Packed

private def oddOnes (word : List Bool) : Bool := word.foldl (fun b x => b ^^ x) false

private theorem oddOnes_mem_DTIME : {w | oddOnes w = true} ∈ DTIME encBits id :=
  setOf_mem_DTIME_of_computableInO
    (ComputableInOWithOutput.foldl_bits_finite encBool (fun b x => b ^^ x) false) (fun _ => le_rfl)

example : oddOnes [true, false, true, true] = true ∧ oddOnes [true, true] = false ∧
    (((2 ^ chunkWidth 1 6) ^ (1 * chunkCount 1 6)) : ℕ).size = 7 ∧
    (((2 ^ chunkWidth 3 17) ^ (3 * chunkCount 3 17)) : ℕ).size = 55 ∧
    BalancedParameters.blockWidth 1024 + BalancedParameters.horizon 1024 *
      ((BalancedParameters.blockWidth 1024).size + 1) = 200 := by decide

private def liftedEncoding : ULift.{1} (List Bool) ↪ List Bool :=
  ⟨ULift.down, ULift.down_injective⟩

example :
    {w | oddOnes w = true} ∈ DSPACE encBits (fun n => Nat.sqrt (n * (Nat.log2 n + 1))) ∧
    (Set.univ : Set (ULift.{1} (List Bool))) ∈
      DSPACE liftedEncoding (fun n => Nat.sqrt (n * (Nat.log2 n + 1))) ∧
    {w | oddOnes w = true} ∈
      DSPACE encBits (fun n => Nat.sqrt ((if n < 10 then 0 else n) *
        (Nat.log2 (if n < 10 then 0 else n) + 1))) := by
  have hlifted : (Set.univ : Set (ULift.{1} (List Bool))) ∈ DTIME liftedEncoding id := by
    obtain ⟨c, h⟩ := computableInTimeAndSpace_of_const (encIn := liftedEncoding)
      (encOut := encBool) true
    exact mem_DTIME_iff_exists_space.mpr ⟨0, c, fun _ => 0, decidableInTimeAndSpace_iff.mpr
      ⟨Function.const _ true, by simpa only [Nat.zero_mul, Nat.zero_add] using h,
        fun _ => by simp⟩⟩
  exact ⟨DTIME_subset_DSPACE_sqrt encBits id (fun _ => le_rfl) oddOnes_mem_DTIME,
    DTIME_subset_DSPACE_sqrt liftedEncoding id (fun _ => le_rfl) hlifted,
    DTIME_subset_DSPACE_sqrt_of_eventually_le encBits
      ((eventually_ge_atTop 10).mono fun n hn => by simp [show ¬n < 10 by omega])
      (DTIME_mono_of_eventually_le
        ((eventually_ge_atTop 10).mono fun n hn => by simp [show ¬n < 10 by omega])
        oddOnes_mem_DTIME)⟩

example :
    DTIME encBits (fun n => ⌊(n : ℝ) ^ (2 - (3 : ℝ))⌋₊) ⊂ DSPACE encBits (fun n => n) ∧
    DTIME encBits (fun n => ⌊(((n + 1) ^ 2 : ℕ) : ℝ) ^ (2 - (1 : ℝ) / 10)⌋₊) ⊂
      DSPACE encBits (fun n => (n + 1) ^ 2) ∧
    DTIME encBits (fun n => n) ⊂ DSPACE encBits (fun n => (n + 1) ^ 2) := by
  have hn : ∀ᶠ n in atTop, n ≤ (n + 1) ^ 2 := Eventually.of_forall fun n => by nlinarith
  refine ⟨DTIME_rpow_sub_ssubset_DSPACE_id (by norm_num),
    DTIME_rpow_sub_ssubset_DSPACE (spaceConstructible_succ_pow 2) hn (by norm_num),
    DTIME_ssubset_DSPACE_of_isLittleO (spaceConstructible_succ_pow 2)
      (Eventually.of_forall fun n => (Nat.log2_le_self n).trans (by nlinarith)) ?_⟩
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil (2 / ε) + 2)] with n hn'
  have hn1 : 1 ≤ n := by omega
  have hlog : Nat.log2 n ≤ n := Nat.log2_le_self n
  rw [max_self, Real.norm_natCast, Real.norm_natCast]
  have hnum : ((n * (Nat.log2 n + 1) : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    have hnat : n * (Nat.log2 n + 1) ≤ 2 * n ^ 2 := by nlinarith
    exact_mod_cast hnat
  have heps : 2 / ε ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 / ε) ≤ n))
  have h1 : 2 ≤ ε * n := by linarith [(div_le_iff₀ hε).mp heps]
  have hcube : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 :=
    pow_le_pow_right₀ (by exact_mod_cast hn1) (by decide)
  have hpow4 : ((((n + 1) ^ 2) ^ 2 : ℕ) : ℝ) ≥ (n : ℝ) ^ 4 := by push_cast; nlinarith
  calc ((n * (Nat.log2 n + 1) : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := hnum
    _ ≤ ε * (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ε * (n : ℝ) ^ 3 := by ring
    _ ≤ ε * (n : ℝ) ^ 4 := by nlinarith
    _ ≤ ε * ((((n + 1) ^ 2) ^ 2 : ℕ) : ℝ) := by gcongr

end CslibFrontierTests.Williams
