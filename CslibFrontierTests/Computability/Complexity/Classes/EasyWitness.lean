/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.EasyWitness.Derandomizer
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEVerifier
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Tactic.PolyTime

/-!
# Easy Witness Concrete Instances

Consolidated concrete TableDerandomizer and ExactLengthVerifier/NEVerifier/QuasiPolyVerifier
witnesses.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Classes.EasyWitness.Derandomizer

open Cslib.Complexity.EasyWitness

/-- The degenerate derandomizer: words of length one, tables `[true]`, no coins. -/
def degenerate : TableDerandomizer where
  domain w := decide (w.length = 1)
  tableBits _ := 0
  check _ T := decide (T = [true])
  proofLen _ := 0
  test _ _ _ := true
  testSize _ := 0
  coinLen _ := 0
  seedBits _ := 0

/-- A certificate of the right length has length `1` on words in the domain. -/
example : degenerate.certLength [true] = 1 ∧ degenerate.certLength [true, true] = 0 := by
  decide

/-- The word `[true]` with the table `[true]` is accepted. -/
example : degenerate.accepts [true] [true] = true := by decide

/-- The word `[true]` with the table `[false]` fails the check. -/
example : degenerate.accepts [true] [false] = false := by decide

/-- The word `[true, true]` is outside the domain. -/
example : degenerate.accepts [true, true] [true] = false := by decide

/-- The language contains `[true]`. -/
example : [true] ∈ degenerate.language := ⟨[true], by decide, by decide⟩

/-- The language does not contain `[true, true]`: its only certificate is empty. -/
example : [true, true] ∉ degenerate.language := by
  rintro ⟨c, hc, h⟩
  have hc' : c = [] := by simpa using hc.trans (by decide : degenerate.certLength _ = 0)
  subst hc'
  revert h
  decide

/-- The certificate need not be the word: `[false]` is accepted with the table `[true]`. -/
example : [false] ∈ degenerate.language := ⟨[true], by decide, by decide⟩

/-- The empty word is outside the domain, so it is not in the language. -/
example : ([] : List Bool) ∉ degenerate.language := by
  rintro ⟨c, hc, h⟩
  have hc' : c = [] := by simpa using hc.trans (by decide : degenerate.certLength [] = 0)
  subst hc'
  revert h
  decide

/-- The same derandomizer with a test that always rejects. -/
def rejecting : TableDerandomizer := { degenerate with test := fun _ _ _ => false }

/-- The verifier rejects the word `[true]` with the table `[true]`: the single seed gives a
rejected run of Arthur's test. -/
example : rejecting.accepts [true] [true] = false := by decide

/-- The language does not contain `[true]`, although a certificate of the right length passes the
check. -/
example : [true] ∉ rejecting.language := by
  rintro ⟨c, hc, h⟩
  have hc1 : c.length = 1 := hc.trans (by decide : rejecting.certLength [true] = 1)
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hc1
  revert h
  cases b <;> decide

end CslibFrontierTests.Computability.Complexity.Classes.EasyWitness.Derandomizer

namespace CslibFrontierTests.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Complexity.EasyWitness
  Turing Turing.MultiTapeTM

/-- The witness length is computable in polynomial time, in binary. -/
private theorem polyTime_witnessLen :
    ComputableInPolyTime (fun x : List Bool => 2 ^ ((x.length + 1) ^ 2)) encBits encNat := by
  have h : ComputableInPolyTime (fun x : List Bool => (x.length + 1) ^ 2) encBits encUnary := by
    polytime
  exact ComputableInPolyTime.binary_two_pow.comp h

/-- A verifier with `2 ^ ((|x| + 1) ^ 2)`-bit witnesses that accepts every one of them. -/
def longVerifier : ExactLengthVerifier where
  witnessLen x := 2 ^ ((x.length + 1) ^ 2)
  verify _ := true
  time p := (encProd encBits encBits p).length
  space _ := 0
  witnessLen_polyTime := polyTime_witnessLen
  verify_computableInO := ComputableInOWithOutput.constZero true

/-- Its witness length and running time are below `2 ^ poly(|x|)`. -/
private theorem longVerifier_bound (x y : List Bool)
    (hy : y.length = longVerifier.witnessLen x) :
    longVerifier.witnessLen x + longVerifier.time (x, y) < 2 ^ (3 * (x.length + 1) ^ 2) := by
  change y.length = 2 ^ ((x.length + 1) ^ 2) at hy
  change 2 ^ ((x.length + 1) ^ 2) + (encProd encBits encBits (x, y)).length <
    2 ^ (3 * (x.length + 1) ^ 2)
  rw [length_encProd]
  simp only [encBits_apply, hy]
  set m := (x.length + 1) ^ 2 with hm
  have hxm : x.length + 1 ≤ m := Nat.le_self_pow (by norm_num) _
  have h1 : m < 2 ^ m := Nat.lt_two_pow_self
  have h2 : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
  have h3 : 2 ^ (3 * m) = 2 ^ m * 2 ^ m * 2 ^ m := by
    rw [show 3 * m = m + m + m by omega, pow_add, pow_add]
  have h4 : 4 * 2 ^ m ≤ 2 ^ m * 2 ^ m * 2 ^ m :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 h2)
  omega

/-- The easy-witness lemma applies to it. -/
example (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly) :
    ∃ c : ℕ, ∀ x : List Bool, ∃ f : BooleanFunction (Nat.clog 2 (2 ^ ((x.length + 1) ^ 2))),
      complexity interpretation (single f) ≤ c * (x.length + 1) ^ c := by
  obtain ⟨c, hc⟩ := easyWitness_of_NEXP_subset_PPoly hN longVerifier ⟨3, 2, longVerifier_bound⟩
  refine ⟨c, fun x => ?_⟩
  obtain ⟨f, hf, -⟩ := hc x (List.replicate (2 ^ ((x.length + 1) ^ 2)) false)
    List.length_replicate rfl
  exact ⟨f, hf⟩

end CslibFrontierTests.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma

namespace CslibFrontierTests.Computability.Complexity.Classes.EasyWitness.Verifier

open Cslib Cslib.Complexity Cslib.Complexity.EasyWitness Turing Turing.MultiTapeTM

/-- The length of a word is computable in polynomial time, in binary. -/
private theorem polyTime_length :
    ComputableInPolyTime (fun x : List Bool => x.length) encBits encNat :=
  ComputableInOWithOutput.lengthNat.computableInPolyTime
    (.of_forall_le 1 1 fun l => by simp [encBits_apply])
    (.of_forall_le 1 1 fun l => by simp [encBits_apply])

/-- The time of the equality test on a pair of words. -/
private def eqTime (p : List Bool × List Bool) : ℕ :=
  ((encBits p.1).length + 1) * ((encBits p.1).length + (encBits p.2).length + 1)

/-- The equality test on a pair of words is computable in quadratic time and linear space. -/
private theorem computableInO_eq :
    ComputableInOWithOutput (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encProd encBits encBits) encBool eqTime
      (fun p => (encProd encBits encBits p).length) :=
  ComputableInOWithOutput.eq encBits

/-- The quadratic time bound on witnesses of the length of the instance. -/
private theorem eqTime_le (x y : List Bool) (hy : y.length = x.length) :
    eqTime (x, y) ≤ 2 * 2 ^ (2 * x.length) := by
  have h : x.length + 1 ≤ 2 ^ x.length := Nat.lt_two_pow_self
  have h2 : 2 ^ (2 * x.length) = 2 ^ x.length * 2 ^ x.length := by rw [two_mul, pow_add]
  simp only [eqTime, encBits_apply, hy]
  rw [h2]
  nlinarith

/-- **The equality verifier**: the witness is the instance itself. -/
def eqVerifier : ExactLengthVerifier where
  witnessLen x := x.length
  verify p := decide (p.1 = p.2)
  time := eqTime
  space p := (encProd encBits encBits p).length
  witnessLen_polyTime := polyTime_length
  verify_computableInO := computableInO_eq

/-- **A verifier for `NE`**: the equality verifier with its exponential bounds. -/
def neVerifier : NEVerifier where
  toExactLengthVerifier := eqVerifier
  witnessLen_lt := ⟨1, fun x => by
    have : x.length + 1 < 2 ^ (x.length + 1) := Nat.lt_two_pow_self
    simp only [eqVerifier, one_mul]
    omega⟩
  time_le := ⟨2, 2, fun x y hy => eqTime_le x y hy⟩

/-- **A verifier for `NQuasiP`**: the equality verifier with its quasi-polynomial bounds. -/
def quasiPolyVerifier : QuasiPolyVerifier where
  toExactLengthVerifier := eqVerifier
  witnessLen_lt := ⟨1, fun x => by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) x.length
    simpa [eqVerifier] using this⟩
  time_le := ⟨4, 2, fun x y hy => by
    have h : x.length + 1 ≤ 2 ^ (Nat.log 2 x.length + 1) :=
      Nat.lt_pow_succ_log_self (b := 2) (by norm_num) x.length
    have hL : 2 * (Nat.log 2 x.length + 1) ≤ (Nat.log 2 x.length + 1) ^ 2 + 1 := by
      nlinarith [sq_nonneg ((Nat.log 2 x.length : ℤ))]
    have h2 : 2 ^ (2 * (Nat.log 2 x.length + 1)) =
        2 ^ (Nat.log 2 x.length + 1) * 2 ^ (Nat.log 2 x.length + 1) := by rw [two_mul, pow_add]
    have h3 : 2 ^ (2 * (Nat.log 2 x.length + 1)) ≤
        2 * 2 ^ (Nat.log 2 x.length + 1) ^ 2 := by
      calc _ ≤ 2 ^ ((Nat.log 2 x.length + 1) ^ 2 + 1) := Nat.pow_le_pow_right (by norm_num) hL
        _ = _ := by rw [pow_succ, mul_comm]
    simp only [eqVerifier, eqTime, encBits_apply, hy]
    rw [h2] at h3
    nlinarith⟩

/-- The verifier accepts a pair of equal words and rejects a pair of different ones. -/
example : eqVerifier.verify ([true], [true]) = true ∧
    eqVerifier.verify ([true], [false]) = false ∧
    eqVerifier.verify ([true, false], [true, false]) = true ∧
    eqVerifier.verify ([true, false], [true]) = false := by decide

/-- Every word is a witness for itself, so the language of the verifier is everything. -/
example : eqVerifier.language = Set.univ :=
  Set.eq_univ_of_forall fun x => (eqVerifier.mem_language_iff x).2 ⟨x, rfl, by simp [eqVerifier]⟩

/-- The language of the equality verifier is in `NE` and in `NQuasiP`. -/
example : eqVerifier.language ∈ NE encBits ∧ eqVerifier.language ∈ NQuasiP encBits :=
  ⟨neVerifier.language_mem_NE, quasiPolyVerifier.language_mem_NQuasiP⟩

end CslibFrontierTests.Computability.Complexity.Classes.EasyWitness.Verifier
