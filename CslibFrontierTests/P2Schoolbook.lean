/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySubtraction

/-!
# Schoolbook binary addition and subtraction: execution, framing, and independent resources

Combines concrete kernel checks, transducer borrow/padding traces, asymmetric pair-encoding
budgets, and independent time/space/degree composition tests for binary addition and subtraction.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.P2Schoolbook

open Turing.MultiTapeTM

section Addition

example :
    let L (p : ℕ × ℕ) := (encProd encNat encNat p).length;
    L (65535, 1) = 34 ∧ L (1, 65535) = 19 ∧
    (L (65535, 1) + 1) ^ 2 = 1225 ∧ (L (1, 65535) + 1) ^ 2 = 400 ∧
    (encNat (65535 + 1)).length = 17 ∧ (encNat (1 + 65535)).length = 17 := by
  decide +kernel

example :
    let emptySum (p : ℕ × ℕ) := decide (p.1 + p.2 = 0);
    ComputableInOWithOutput emptySum (encProd encNat encNat) encBool
      (fun p => ((encProd encNat encNat p).length + 1) ^ 2)
      (fun p => (encProd encNat encNat p).length + 1) ∧
    emptySum (0, 0) = true ∧ emptySum (0, 9) = false ∧ emptySum (9, 0) = false := by
  exact ⟨ComputableInOWithOutput.natIsZero.comp_linear ComputableInOWithOutput.natAdd,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

example :
    let total (p : ℕ × ℕ) := (p.1 + p.2) + (p.1 + p.2);
    ComputableInDegree total (encProd encNat encNat) encNat 2 1 ∧
    ComputableInSpaceWithOutput total (encProd encNat encNat) encNat
      (fun p => (encProd encNat encNat p).length) ∧
    total (0, 0) = 0 ∧ total (3, 10) = 26 ∧ total (10, 3) = 26 ∧
    total (65535, 1) = 131072 := by
  dsimp only
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · fail_if_success fun_prop
    have hinputs : ComputableInDegree (fun p : ℕ × ℕ => (p.1, p.2))
        (encProd encNat encNat) (encProd encNat encNat) 1 1 := by
      fun_prop (disch := first | apply le_refl | omega)
    have hsum := computableInDegree_add.comp hinputs
    exact (computableInDegree_add.comp (hsum.prod hsum)).mono
  · have hsum := ComputableInSpaceWithOutput.budget_natAdd
      (ComputableInSpaceWithOutput.fst encNat encNat)
        (ComputableInSpaceWithOutput.snd encNat encNat)
    exact ComputableInSpaceWithOutput.budget_natAdd hsum hsum

end Addition

section Subtraction

example :
    let run (a b : ℕ) := (BinarySub.digitPairs (a, b)).foldl BinarySub.subStep (false, []);
    run 0 0 = (false, []) ∧
    (run 9 0).1 = false ∧ (run 9 0).2.foldr Nat.bit 0 = 9 ∧
    run 7 7 = (false, List.replicate 6 false) ∧
    (run 0 9).1 = true ∧ (run 3 10).1 = true ∧
    (run 10 3).1 = false ∧ (run 10 3).2.foldr Nat.bit 0 = 7 := by
  decide +kernel

example :
    let run := BinarySub.zipTransducer.run false (65536 : ℕ).bits (1 : ℕ).bits;
    run = List.replicate 16 true ++ [false] ∧ encNat (ofBits run) = List.replicate 16 true := by
  have h₁ : (65536 : ℕ).bits = List.replicate 16 false ++ [true] := by decide +kernel
  have h₂ : (1 : ℕ).bits = [true] := by decide +kernel
  have hrun : BinarySub.zipTransducer.run false (65536 : ℕ).bits (1 : ℕ).bits =
      List.replicate 16 true ++ [false] := by
    rw [h₁, h₂]
    simp [List.replicate, BinarySub.zipTransducer, BinarySub.subStep, BinarySub.borrow]
  refine ⟨hrun, ?_⟩
  rw [hrun, encNat_apply, bits_ofBits]
  decide +kernel

example : (65536 : ℕ) - 1 = 65535 ∧ (3 : ℕ) - 10 = 0 := by
  constructor
  · rw [BinarySub.sub_eq (65536, 1)]; decide +kernel
  · rw [BinarySub.sub_eq (3, 10)]; decide +kernel

example :
    let L (p : ℕ × ℕ) := (encProd encNat encNat p).length;
    L (3, 10) = 9 ∧ L (10, 3) = 11 ∧
    (L (3, 10) + 1) ^ 2 = 100 ∧ (L (10, 3) + 1) ^ 2 = 144 ∧
    (encNat (10 - 3)).length = 3 ∧ (encNat (3 - 10)).length = 0 ∧
    L (65536, 65537) = 52 ∧ (L (65536, 65537) + 1) ^ 2 = 2809 := by
  decide +kernel

example :
    let L (p : ℕ × ℕ) := (encProd encNat encNat p).length;
    let remaining (p : ℕ × ℕ) := p.1 - p.2 - 1;
    ComputableInOWithOutput remaining (encProd encNat encNat) encNat
      (fun p => (L p + 1) ^ 2) (fun p => L p + 1) ∧
    ComputableInSpaceWithOutput remaining (encProd encNat encNat) encNat (fun p => L p + 1) ∧
    ComputableInPolyTime remaining (encProd encNat encNat) encNat ∧
    remaining (10, 3) = 6 ∧ remaining (3, 10) = 0 ∧ remaining (65537, 65536) = 0 := by
  dsimp only
  have h :=
    ComputableInOWithOutput.natPred.comp
    (ComputableInOWithOutput.of_linear ComputableInDegree.natSub)
  have hlen (p : ℕ × ℕ) :
      (encNat (p.1 - p.2)).length ≤ (encProd encNat encNat p).length := by
    have hsize : (encNat (p.1 - p.2)).length ≤ (encNat p.1).length := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using
        Nat.size_le_size (Nat.sub_le p.1 p.2)
    exact hsize.trans (length_le_encProd_left encNat encNat p)
  have hremaining : ComputableInOWithOutput (fun p : ℕ × ℕ => p.1 - p.2 - 1)
      (encProd encNat encNat) encNat
      (fun p => ((encProd encNat encNat p).length + 1) ^ 2)
      (fun p => (encProd encNat encNat p).length + 1) := by
    refine h.mono 2 (fun p => ?_) (fun p => ?_)
    · have hpow := Nat.pow_le_pow_left (Nat.succ_le_succ (hlen p)) 2
      nlinarith
    · have := hlen p
      omega
  refine ⟨hremaining, ComputableInSpaceWithOutput.of_inO hremaining, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact ComputableInPolyTime.binary_sub'
    (ComputableInPolyTime.binary_sub' (ComputableInPolyTime.fst encNat encNat)
      (ComputableInPolyTime.snd encNat encNat)) (ComputableInPolyTime.const 1)

example : ComputableInOWithOutput (fun w : List Bool => ofBits w - 1) encBits encNat
      (fun w => (w.length + 1) ^ 2) (fun w => w.length + 1) ∧
    ofBits ([] : List Bool) - 1 = 0 ∧
    ofBits (List.replicate 17 false) - 1 = 0 ∧
    ofBits [false, false, true, false, false] - 1 = 3 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have h := ComputableInOWithOutput.natPred.comp ComputableInOWithOutput.bitsToNat
  refine h.mono 2 (fun w => ?_) (fun w => ?_)
  · have hlen : (encNat (ofBits w)).length ≤ w.length := by
      rw [encNat_apply, bits_ofBits]
      exact (List.rdropWhile_prefix (!·) w).length_le
    have hpow := Nat.pow_le_pow_left (Nat.succ_le_succ hlen) 2
    nlinarith
  · have hlen : (encNat (ofBits w)).length ≤ w.length := by
      rw [encNat_apply, bits_ofBits]
      exact (List.rdropWhile_prefix (!·) w).length_le
    omega

example : encNat (ofBits []) = [] ∧
    encNat (ofBits (List.replicate 17 false)) = [] ∧
    encNat (ofBits [false, false, true, false, false]) = [false, false, true] := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [encNat_apply, bits_ofBits] <;> decide +kernel

end Subtraction

end CslibFrontierTests.P2Schoolbook
