/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Hierarchy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Complexity.FineGrained.Padding
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.ExponentialDesign

/-!
# Exponential-time oracle, padding, and design tests

Consolidated tests for exponential-time oracle classes, unary power-exp
padding majorants, and explicit Nisan-Wigderson designs.
-/

set_option linter.privateModule false

/-! ## Regression tests for exponential time relative to an oracle -/
namespace Section_ExponentialOracle
namespace CslibFrontierTests.ExponentialOracle

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- `E ^ NP` contains the exponential-time diagonal, which is not in `P`. -/
example : ∃ L ∈ ENP encBits, L ∉ P encBits :=
  ⟨{x | diagonal x = true},
    E_subset_ENP encBits (mem_E_iff.mpr
      ⟨4, setOf_mem_DTIME_of_computableInO computableInO_diagonal fun _ => le_rfl⟩),
    diagonal_notMem_P⟩

/-- Writing `2 ^ |x|` in unary takes time `O(2 ^ (2 * |x|))`. -/
theorem computableInO_two_pow_length :
    ComputableInOWithOutput (fun x : List Bool => 2 ^ x.length) encBits encUnary
      (fun x => 2 ^ (2 * (encBits x).length)) (fun x => 2 ^ (2 * (encBits x).length)) := by
  refine (ComputableInOWithOutput.unary_two_pow.comp ComputableInOWithOutput.lengthUnary).mono 2
    (fun x => ?_) (fun x => ?_)
  all_goals
    have h₁ : x.length + 1 ≤ 2 ^ x.length := Nat.lt_two_pow_self
    have h₂ : 2 ^ x.length ≤ 2 ^ (2 * x.length) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h₃ : (x.length + 1) * 2 ^ x.length ≤ 2 ^ (2 * x.length) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul_right _ h₁
    simp only [coe_encBits, id_eq]
    omega

/-- **Exponentially long requests.** Relative to any `A`, exponential time decides whether the
word of `2 ^ |x|` ones is in `A`: pad, then ask once. -/
example (A : Set (List Bool)) :
    {x : List Bool | List.replicate (2 ^ x.length) true ∈ A} ∈ EWithOracle A encBits := by
  have hM : {n : ℕ | List.replicate n true ∈ A} ∈ PWithOracle A encUnary :=
    PolyTimeReducible.mem_PWithOracle
      ⟨fun n => List.replicate n true, ComputableInPolyTime.of_eq fun _ => rfl, fun _ => Iff.rfl⟩
      (mem_PWithOracle_self A)
  have h := preimage_mem_EWithOracle hM computableInO_two_pow_length
  exact h

/-- `NP` lies inside `E ^ NP`; with `E ⊆ E ^ NP`, both inclusions are available. -/
example : NP encBits ⊆ ENP encBits := NP_subset_ENP

end CslibFrontierTests.ExponentialOracle
end Section_ExponentialOracle

/-! ## Exponential padding and a unary majorant at a sublinear power. -/
namespace Section_ExponentialPadding
open Cslib.Complexity Turing.MultiTapeTM

example :
    {y : List Bool | (fun _ : List Bool × ℕ => false) (y, 2 ^ y.length) = true} ∈ E encBits ∧
      {y : List Bool | (fun _ : List Bool × ℕ => true) (y, 2 ^ y.length) = true} ∈
        E encBits :=
  ⟨setOf_mem_E_of_computableInPolyTime_pad (ComputableInPolyTime.const false),
    setOf_mem_E_of_computableInPolyTime_pad (ComputableInPolyTime.const true)⟩

/-- A machine can allocate a seed of at least `2 ^ √(n + 1) * (n + 1)` bits with a power
below one. Check the length guarantee at `n = 3`, where the requested length is exactly 16. -/
example :
    ∃ (q : ℝ) (seedLength : ℕ → ℕ), 1 / 2 < q ∧ q < 1 ∧
      ComputableInPowerExpTime seedLength encUnary encUnary id q ∧ 16 ≤ seedLength 3 := by
  obtain ⟨q, seedLength, hq, _, hq₁, hseed, hlen⟩ :=
    exists_computableInPowerExpTime_unary_majorant (p := 1 / 2)
      (ComputableInPolyTime.id' : ComputableInPolyTime id encUnary encUnary) (by norm_num) 1 1
  refine ⟨q, seedLength, hq, hq₁, hseed, ?_⟩
  have h := hlen 3
  have hsqrt : (3 + 1 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (3 + 1 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [encUnary_apply, List.length_replicate, Nat.cast_ofNat, Nat.cast_one,
    one_mul, pow_one, hsqrt] at h
  rw [Real.rpow_two] at h
  exact_mod_cast (show (16 : ℝ) ≤ seedLength 3 by linarith)
end Section_ExponentialPadding

/-! ## Checked client of Goldreich Exercise 8.19: the exponential-time set system for `γ = 1 / 4`,
Checked client of Goldreich Exercise 8.19: the exponential-time set system for `γ = 1 / 4`, -/
namespace Section_ExponentialDesign
namespace CslibFrontierTests.ExponentialDesign

open Cslib.Crypto.PRG.NisanWigderson Finset Turing.MultiTapeTM

example : ∃ (S : ℕ × ℕ → List Bool) (ℓ m : ℕ → ℕ) (δ c : ℝ) (k₀ : ℕ),
    Cslib.Complexity.ComputableInExpTime S (encProd encUnary encNat) encBits (fun p => p.1) δ ∧
    (∀ k i, i < ℓ k → (S (k, i)).length = k ∧ #(maskBlock k (S (k, i))) = m k) ∧
    (∀ k i j, i < ℓ k → j < ℓ k → i ≠ j →
      (#(maskBlock k (S (k, i)) ∩ maskBlock k (S (k, j))) : ℝ) ≤ 1 / 4 * m k) ∧
    0 < c ∧ ∀ k ≥ k₀, c * k ≤ m k ∧ (2 : ℝ) ^ (c * k) ≤ ℓ k :=
  exists_computableInExpTime_design (by norm_num)

example : #(maskBlock 41 (expDesign 2 41 3)) = 2 :=
  card_maskBlock_expDesign le_rfl le_rfl (by norm_num)

example : #(maskBlock 41 (expDesign 2 41 0) ∩ maskBlock 41 (expDesign 2 41 3)) ≤ 1 :=
  card_maskBlock_inter_expDesign_le le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)

end CslibFrontierTests.ExponentialDesign
end Section_ExponentialDesign
