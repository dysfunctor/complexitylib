/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.EasyWitnessLemma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Tactic.PolyTime

/-!
# Test for the easy-witness lemma for `NQuasiP`

The hypotheses of the lemma are satisfiable by a verifier whose witnesses are longer than every
polynomial: `2 ^ (L (L + 2))` bits, where `L = log₂ |x|`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Lemma

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Complexity.EasyWitness
  Turing Turing.MultiTapeTM

/-- The witness length is computable in polynomial time, in binary. -/
private theorem polyTime_witnessLen :
    ComputableInPolyTime
      (fun x : List Bool => 2 ^ (Nat.log 2 x.length * (Nat.log 2 x.length + 2)))
      encBits encNat := by
  have h : ComputableInPolyTime
      (fun x : List Bool => Nat.log 2 x.length * (Nat.log 2 x.length + 2))
      encBits encUnary := by
    polytime
  exact ComputableInPolyTime.binary_two_pow.comp h

/-- The witness length is below `2 ^ ((L + 1) ^ 2)`. -/
private theorem witnessLen_succ_le (L : ℕ) : 2 ^ (L * (L + 2)) + 1 ≤ 2 ^ (L + 1) ^ 2 := by
  have h : (L + 1) ^ 2 = L * (L + 2) + 1 := by ring
  rw [h, pow_succ]
  have : 1 ≤ 2 ^ (L * (L + 2)) := Nat.one_le_two_pow
  omega

/-- A verifier with quasi-polynomially long witnesses that accepts every one of them. -/
def longVerifier : QuasiPolyVerifier where
  witnessLen x := 2 ^ (Nat.log 2 x.length * (Nat.log 2 x.length + 2))
  verify _ := true
  time p := (encProd encBits encBits p).length
  space _ := 0
  witnessLen_polyTime := polyTime_witnessLen
  verify_computableInO := ComputableInOWithOutput.constZero true
  witnessLen_lt := ⟨2, fun _ => witnessLen_succ_le _⟩
  time_le := ⟨8, 2, fun x y hy => by
    rw [length_encProd]
    simp only [encBits_apply, hy]
    have hx : x.length + 1 ≤ 2 ^ (Nat.log 2 x.length + 1) :=
      Nat.lt_pow_succ_log_self (b := 2) (by norm_num) x.length
    have hmono : 2 ^ (Nat.log 2 x.length + 1) ≤ 2 ^ (Nat.log 2 x.length + 1) ^ 2 :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) _)
    have hlen := witnessLen_succ_le (Nat.log 2 x.length)
    omega⟩

/-- The easy-witness lemma applies to it. -/
example {κ : ℕ} (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits →
      ∃ c : ℕ, L ∈ SIZE fun n => 2 ^ (c * (Nat.log 2 n + 1) ^ κ)) :
    ∃ K c : ℕ, ∀ x : List Bool, ∃ f : BooleanFunction (Nat.clog 2 (longVerifier.witnessLen x)),
      complexity interpretation (single f) ≤ 2 ^ (c * (Nat.log 2 x.length + 1) ^ K) := by
  obtain ⟨K, hK⟩ := QuasiPoly.easyWitness_of_NQuasiP_subset_SIZE hN
  obtain ⟨c, hc⟩ := hK longVerifier
  refine ⟨K, c, fun x => ?_⟩
  obtain ⟨f, hf, -⟩ := hc x (List.replicate (longVerifier.witnessLen x) false)
    List.length_replicate rfl
  exact ⟨f, hf⟩

end CslibFrontierTests.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Lemma
