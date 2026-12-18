/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.KZG
public import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Protocols.KZG.Concrete
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete and Boundary Tests for KZG Polynomial Commitments

Concrete `ZMod 11` pairing tests reusing `CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields`:
1. Single-point concrete `kzgVerifySingle` evaluation via `decide`
   (`kzgVerifySingle_concrete_decide`).
2. Equivocation `1`-SDH witness extraction (`extractTrapdoor_of_equivocation`, tested by
   `kzgExtractTrapdoor_equivocation_zmod11`) recovering `(7 - 4)⁻¹ = 4 : ZMod 11`.
3. Negative and boundary checks for wrong evaluation (`kzgVerifySingle_wrong_value_false`),
   wrong proof (`kzgVerifySingle_wrong_proof_false`), and degree-bound overflow
   (`kzgCommit_degree_overflow_mismatch` with `f.natDegree > d`).
-/

public section

namespace CslibFrontierTests.Crypto.KZG

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.KZG Polynomial Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups

/-- Encoded multiplication modulo `p` on binary representations. -/
def kzgPairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- Toy prime-order symmetric pairing over `ZMod p` for concrete KZG tests. -/
abbrev testPairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self primeFields.self
    (fun _ u v => u * v)
    (fun _ α β => by simp [primeFields, self])
    kzgPairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp only [kzgPairEncoded, primeFields, self, ofBits_bits, ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

/-- Test prime group parameter `p = 11`. -/
abbrev d11 : PrimeDesc := ⟨11, by norm_num⟩

local instance : Fact (Nat.Prime 11) := ⟨d11.property⟩

/-- Honest degree-3 SRS over `ZMod 11` with trapdoor `τ = 7`. -/
noncomputable def srs11 : KZGSRS testPairing d11 3 :=
  KZGSRS.setup testPairing d11 3 7

/-- Explicit concrete SRS over `ZMod 11` matching `τ = 7`. -/
def srs11Concrete : KZGSRS testPairing d11 3 where
  g0Pow := ![1, 7, 5, 2]
  g1Tau := 7
  g1Pow := ![1, 7, 5, 2]

theorem kzgVerifySingle_concrete_decide :
    kzgVerifySingle srs11Concrete 3 4 5 3 = true := by
  rw [kzgVerifySingle_eq_true_iff]
  simp only [srs11Concrete, testPairing, PairingGroupFamily.ofSmulGenerator,
    bilinearOfSmulGenerator_apply, primeFields, self, smul_eq_mul, mul_one]
  decide

theorem kzgExtractTrapdoor_equivocation_zmod11 :
    let w := kzgExtractTrapdoor (P := testPairing) (desc := d11) 5 3 8 2
    (7 : ZMod 11) ≠ 4 ∧ w = (7 - 4 : ZMod 11)⁻¹ ∧ w = 4 ∧
      testPairing.pair d11 w (srs11.g1Tau - (4 : ZMod 11) • testPairing.G₁.generator d11) =
        testPairing.GT.generator d11 := by
  have hv1 : kzgVerifySingle srs11 3 4 5 3 = true := by
    rw [kzgVerifySingle_eq_true_iff]
    simp only [srs11, KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator,
      bilinearOfSmulGenerator_apply, primeFields, self, smul_eq_mul, mul_one]
    decide
  have hv2 : kzgVerifySingle srs11 3 4 8 2 = true := by
    rw [kzgVerifySingle_eq_true_iff]
    simp only [srs11, KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator,
      bilinearOfSmulGenerator_apply, primeFields, self, smul_eq_mul, mul_one]
    decide
  obtain ⟨hne, hw, hpair⟩ :=
    extractTrapdoor_of_equivocation (P := testPairing) (desc := d11) (d := 3) 7 3 4 5 3 8 2
      (by decide) hv1 hv2
  have hw4 : kzgExtractTrapdoor (P := testPairing) (desc := d11) 5 3 8 2 = 4 := by
    have hmul : (7 - 4 : ZMod 11) * 4 = 1 := by decide
    have hinv : (7 - 4 : ZMod 11)⁻¹ = 4 := inv_eq_of_mul_eq_one_right hmul
    simpa [testPairing, primeFields, hinv] using hw
  exact ⟨hne, by simpa [testPairing, primeFields] using hw, hw4, hpair⟩

theorem kzgVerifySingle_wrong_value_false :
    kzgVerifySingle srs11Concrete 3 4 6 3 = false := by
  simp only [kzgVerifySingle, decide_eq_false_iff_not, srs11Concrete, testPairing,
    PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply, primeFields, self,
    smul_eq_mul, mul_one]
  decide

theorem kzgVerifySingle_wrong_proof_false :
    kzgVerifySingle srs11Concrete 3 4 5 4 = false := by
  simp only [kzgVerifySingle, decide_eq_false_iff_not, srs11Concrete, testPairing,
    PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply, primeFields, self,
    smul_eq_mul, mul_one]
  decide

theorem kzgCommit_degree_overflow_mismatch :
    let srs2 := KZGSRS.setup testPairing d11 2 7
    kzgCommit srs2 (X ^ 3 : Polynomial (ZMod 11)) ≠
      ((X ^ 3 : Polynomial (ZMod 11)).eval 7) • testPairing.G₀.generator d11 := by
  intro srs2 h
  have hc : kzgCommit srs2 (X ^ 3 : Polynomial (ZMod 11)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : i.val ≠ 3 := by omega
    simp [coeff_X_pow, hi]
  have he : ((X ^ 3 : Polynomial (ZMod 11)).eval 7) • testPairing.G₀.generator d11 =
      (2 : ZMod 11) := by
    simp only [eval_pow, eval_X, smul_eq_mul, mul_one]
    decide
  rw [hc, he] at h
  exact (by decide : (0 : ZMod 11) ≠ 2) h

section ConcreteKzgTests

open Cslib.Crypto.BonehBoyenSig Cslib.Crypto.Protocols
open NNReal

private theorem kzgVerifySingle_srs11 (y π : ZMod 11)
    (hdec : (3 - y) = π * (7 - 4)) :
    kzgVerifySingle srs11 3 4 y π = true := by
  rw [kzgVerifySingle_eq_true_iff]
  simp only [srs11, KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator,
    bilinearOfSmulGenerator_apply, PrimeFieldGroups.primeFields, PrimeOrderGroupFamily.self,
    smul_eq_mul, mul_one]
  exact hdec

/-- Concrete single-point KZG equivocation on `testPairing` (`d11`, `τ = 7`, `comm = 3`,
`point = 4`, `(5, 3)` vs `(8, 2)`). -/
private theorem kzg_testPairing_singleSrs_equivocation_d11 :
    let b : testPairing.EvalEquivocation d11 := ⟨3, 4, 5, 3, 8, 2⟩
    isEvalEquivocation testPairing d11 3 7 b = true := by
  intro b
  have hne : (5 : ZMod (testPairing.G₀.order d11)) ≠ 8 := by decide
  simp only [isEvalEquivocation, b, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hne, kzgVerifySingle_srs11 5 3 (by decide)⟩, kzgVerifySingle_srs11 8 2 (by decide)⟩

/-- Non-trivial input-reading KZG binding adversary on `testPairing` that reads the first encoded
power `inp.powers.getD 0 []` from `QSDHInput` and targets `τ = 0`. -/
private def kzgSrsReaderAttacker : KzgBindAdversary testPairing :=
  fun _ inp => pure ⟨0, 1, 0, 0, 1, (ofBits (inp.powers.getD 0 []) : ZMod inp.desc.val)⟩

private theorem computableInPolyTime_kzgSrsReaderAttacker :
    ComputableInPolyTime
      (fun x : ℕ × QSDHInput testPairing =>
        PairingGroupFamily.EvalEquivocation.encode x.2.desc ⟨0, 1, 0, 0, 1,
          (ofBits (x.2.powers.getD 0 []) : ZMod x.2.desc.val)⟩)
      (encProd encUnary (encQSDHInput testPairing))
      PairingGroupFamily.encEvalEquivocationWord := by
  have hd : ComputableInPolyTime (fun x : ℕ × QSDHInput testPairing => x.2.desc)
      (encProd encUnary (encQSDHInput testPairing)) testPairing.G₀.encDesc := by fun_prop
  have hpow : ComputableInPolyTime (fun x : ℕ × QSDHInput testPairing => x.2.powers)
      (encProd encUnary (encQSDHInput testPairing)) (encList encBits) := by fun_prop
  have hhead : ComputableInPolyTime
      (fun x : ℕ × QSDHInput testPairing => x.2.powers.getD 0 [])
      (encProd encUnary (encQSDHInput testPairing)) encBits :=
    ComputableInPolyTime.listGetDWithInput hpow (ComputableInPolyTime.const 0) []
  have hg0 : ComputableInPolyTime
      (fun x : ℕ × QSDHInput testPairing =>
        testPairing.G₀.encode x.2.desc (ofBits (x.2.powers.getD 0 []) : ZMod x.2.desc.val))
      (encProd encUnary (encQSDHInput testPairing)) encBits := by
    have hmod : ComputableInPolyTime
        (fun x : ℕ × QSDHInput testPairing =>
          (ofBits (x.2.powers.getD 0 []) % x.2.desc.val).bits)
        (encProd encUnary (encQSDHInput testPairing)) encBits :=
      (ComputableInPolyTime.binary_mod'
        (Decoder.nat.computableInPolyTime.comp hhead)
        (computableInPolyTime_val.comp hd)).encoding_comp
    exact hmod.of_enc_eq fun x => by
      have : NeZero x.2.desc.val := ⟨x.2.desc.property.ne_zero⟩
      simp [testPairing, primeFields, ZMod.val_natCast]
  have h0 : ComputableInPolyTime
      (fun x : ℕ × QSDHInput testPairing => testPairing.G₀.encode x.2.desc 0)
      (encProd encUnary (encQSDHInput testPairing)) encBits :=
    (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).of_enc_eq fun x => by
      have : NeZero x.2.desc.val := ⟨x.2.desc.property.ne_zero⟩
      simp [testPairing, primeFields]
  have h1 : ComputableInPolyTime (fun _ : ℕ × QSDHInput testPairing => (1 : ℕ))
      (encProd encUnary (encQSDHInput testPairing)) encNat := ComputableInPolyTime.const 1
  have hz : ComputableInPolyTime (fun _ : ℕ × QSDHInput testPairing => (0 : ℕ))
      (encProd encUnary (encQSDHInput testPairing)) encNat := ComputableInPolyTime.const 0
  have h1val : ComputableInPolyTime
      (fun x : ℕ × QSDHInput testPairing => (1 : ZMod (testPairing.G₀.order x.2.desc)).val)
      (encProd encUnary (encQSDHInput testPairing)) encNat := by
    refine h1.of_enc_eq fun x => ?_
    have : Fact (1 < testPairing.G₀.order x.2.desc) := ⟨(testPairing.G₀.prime_order _).one_lt⟩
    exact congrArg encNat (ZMod.val_one (testPairing.G₀.order x.2.desc))
  refine (PairingGroupFamily.encEvalEquivocationWord_mk_polyTime h0 h1val hz h0 h1val hg0).of_enc_eq
    fun x => ?_
  have : NeZero (testPairing.G₀.order x.2.desc) := ⟨(testPairing.G₀.prime_order _).ne_zero⟩
  simp only [PairingGroupFamily.EvalEquivocation.encode, ZMod.val_zero]

/-- `kzgSrsReaderAttacker` is strict PPT, reads `inp.powers.getD 0 []`, and breaks both
`kzgEvalBindingGame` and the reduced `BonehBoyenSig.qsdhGame` on `testPairing` at `d11` with
probability at least `1 / 11`. -/
private theorem kzg_srsReader_d11_nonVacuity (d : ℕ → ℕ) (n : ℕ) :
    kzgSrsReaderAttacker.IsPPT ∧
      (kzgBindToQsdhAdversary kzgSrsReaderAttacker).IsPPT ∧
      (1 : ℝ≥0) / 11 ≤ Game.succProbability (kzgEvalBindingGame testPairing
        (fun _ => PMF.pure d11) d kzgSrsReaderAttacker n) ∧
      (1 : ℝ≥0) / 11 ≤ Game.succProbability (qsdhGame testPairing d
        (fun _ => PMF.pure d11) (kzgBindToQsdhAdversary kzgSrsReaderAttacker) n) := by
  have hppt : kzgSrsReaderAttacker.IsPPT := by
    refine computableInPolyTime_kzgSrsReaderAttacker.isPPTOn.congr fun x => ?_
    dsimp only [kzgSrsReaderAttacker]
    simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
  have heq : kzgEvalBindingGame testPairing (fun _ => PMF.pure d11) d
        kzgSrsReaderAttacker n =
      kzgEvalBindingGame testPairing (fun _ => PMF.pure d11) d
        (kzgZeroTauAttacker testPairing) n := by
    simp only [kzgEvalBindingGame]
    refine congrArg ((PMF.pure d11).bind) (funext fun desc => ?_)
    refine congrArg _ (funext fun τ => ?_)
    have : Fact (1 < desc.val) := ⟨desc.property.one_lt⟩
    dsimp only [kzgSrsReaderAttacker, kzgZeroTauAttacker]
    have hg0 : ((testPairing.G₀.powerTable desc (d n) τ).getD 0 []) =
        testPairing.G₀.encode desc (testPairing.G₀.generator desc) := by
      simp [PrimeOrderGroupFamily.powerTable]
    rw [hg0]
    have hval1 : ((ofBits (testPairing.G₀.encode desc (testPairing.G₀.generator desc)) : ℕ) :
        ZMod desc.val) = testPairing.G₀.generator desc := by
      simp [ZMod.val_one, ofBits]
    rw [hval1]
  have hlow : (1 : ℝ≥0) / 11 ≤ Game.succProbability (kzgEvalBindingGame testPairing
      (fun _ => PMF.pure d11) d kzgSrsReaderAttacker n) := by
    rw [heq]
    simpa [d11] using succProbability_kzgZeroTauAttacker_ge testPairing d11 d n
  exact ⟨hppt, isPPT_kzgBindToQsdhAdversary hppt, hlow,
    hlow.trans (succProbability_kzgEvalBindingGame_le testPairing (fun _ => PMF.pure d11) d
      kzgSrsReaderAttacker n)⟩

end ConcreteKzgTests

end CslibFrontierTests.Crypto.KZG
