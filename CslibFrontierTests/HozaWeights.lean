/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Reachability.MinIsolation.Collisions
import CslibFrontier.Algorithms.Reachability.MinIsolation.Generator.Scale
import CslibFrontier.Algorithms.Reachability.MinIsolation.Generator.SeedRank
import CslibFrontier.Algorithms.Reachability.MinIsolation.Generator.SeedWeight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import Mathlib.Data.Nat.PadicValNat

/-! # Hoza base-six weights, digit scan, seed rank, scaling, and collision checks -/

set_option linter.privateModule false

namespace CslibFrontierTests.HozaWeights

open Cslib Cslib.Reachability.Hoza

private theorem valuation_four : padicValNat 2 4 = 2 := by
  change (Nat.maxPowDvdDiv 2 4).1 = 2
  rw [Nat.maxPowDvdDiv_of_pow_mul_eq (by decide) (show 2 ^ 2 * 1 = 4 by decide) (by decide)]

example : coefficient 4 (0 : Fin 2) = 216 := by
  rw [coefficient, scaleAccumulatedWeight, valuation_four]
  decide

example : coefficient 4 (1 : Fin 2) = 36 := by
  rw [coefficient, scaleAccumulatedWeight, valuation_four]
  decide

example : vertexWeight (ℓ := 2) (fun (_ : Unit) _ => true) (fun _ => true) 0 () = 0 := rfl

example : scaleAccumulatedWeight 12 5 = 180 := by
  have h : multiplicity (2 : ℕ) 12 = 2 :=
    multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  simpa only [scaleAccumulatedWeight, Nat.padicValNat_def, h] using
    (show (6 : ℕ) ^ 2 * 5 = 180 by decide)

example : BinaryField.fieldMulMod [true, true, true] [false, true] [false, true] =
    [true, true] := by decide

open Finset in
example :
    let layers := Icc 1 1
    let code (v : Bool) (_ : Fin 2) := v
    let column (v : Bool) (_ : ℕ) := v
    let f seed := minIntervalWeight code seed layers column {false} (singleton_nonempty _)
    let g seed := minIntervalWeight code seed layers column {true} (singleton_nonempty _)
    (univ.filter fun seed => f seed = g seed).card ≤ 1 := by
  intro layers code column f g
  have hmax : ∀ i ∈ layers, multiplicity 2 i ≤ multiplicity 2 1 := by
    intro i hi
    have hi' : i = 1 := by simpa [layers] using hi
    subst i
    rfl
  have h := card_tyingSeeds_le code (by decide) (by decide) hmax column
    (singleton_nonempty false) (singleton_nonempty true) false true
    (fun p hp => mem_singleton.mp hp) (fun p hp => mem_singleton.mp hp)
  simpa [f, g, layers, show hammingDist (code false) (code true) = 2 by decide] using h

section SeedDigitsAndRank

open Cslib.Reachability.Hoza.SeedRank Turing.MultiTapeTM
    Turing.MultiTapeTM.ComputableInSpaceWithOutput

private def maskCode (enabled : Bool) (j : ℕ) : Bool :=
  enabled && !(decide (j = 1))

private theorem maskCode_inSpace :
    ComputableInSpaceWithOutput (fun p : Bool × ℕ => maskCode p.1 p.2)
      (encProd encBool encNat) encBool
      (fun p => (encProd encBool encNat p).length) :=
  budget_boolAnd (fst encBool encNat)
    (budget_boolNot (budget_natEq (snd encBool encNat) (budget_const 1)))

example : ((SeedDigits.machine maskCode true).run [true, true, true] 4).accumulator = 37 := by
  rw [show 4 = [true, true, true].length + 1 from rfl, SeedDigits.run_at_end]
  rfl

example :
    ComputableInSpaceWithOutput
      (fun seed =>
        scaleAccumulatedWeight 12 (SeedDigits.maskedPrefix (maskCode true) seed seed.length))
      encBits encNat List.length := by
  have hscan := SeedDigits.maskedSeed_inSpace encBool maskCode true maskCode_inSpace
  have hpack := budget_prod (budget_const (encB := encNat) 12) hscan
  exact (budget_comp_linear scaleAccumulatedWeight_inSpace hpack).of_enc_eq fun _ => rfl

private def contextBit (ctx : Bool) (_ : ℕ) : Bool := ctx

example : accumulateRank contextBit ⟨true, 1, 3⟩ = 36 := by decide +kernel

example : weightRank contextBit ⟨⟨true, 1, 3⟩, 0⟩ = 0 := rfl

example : weightRank contextBit ⟨⟨true, 1, 3⟩, 12⟩ = scaleAccumulatedWeight 12 36 := by
  have ha : accumulateRank contextBit ⟨true, 1, 3⟩ = 36 := by decide +kernel
  change scaleAccumulatedWeight 12 (accumulateRank contextBit ⟨true, 1, 3⟩) = _
  rw [ha]

end SeedDigitsAndRank

end CslibFrontierTests.HozaWeights
