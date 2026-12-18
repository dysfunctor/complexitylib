/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import Mathlib.Data.Nat.Bitwise
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Tactic.EncLen

/-!
# Linear bounds for binary bitwise operations and right shift

`natBitwise` uses one zip-transducer pass for the operations behind `natAnd` and `natXor`.
`binaryMinUnary` compares the binary shift count with a unary cap before converting the
minimum back to unary. In `natShiftRight` the cap is the length of the dividend in bits.
Thus even a large binary count needs only linear time and linear output length.
-/

public section

namespace Turing.MultiTapeTM.ComputableInDegree

private def bitwiseZip (op : Bool → Bool → Bool) : ZipTransducer Unit where
  q₀ := ()
  step _ x := ((), [match x with
    | (some a, some b) => op a b
    | (some a, none) => a && op true false
    | (none, some b) => b && op false true
    | (none, none) => false])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private theorem bitwiseZip_value (op : Bool → Bool → Bool) (m n : ℕ) :
    ofBits ((bitwiseZip op).run () m.bits n.bits) = Nat.bitwise op m n := by
  have left (v : List Bool) : ofBits ((bitwiseZip op).run () [] v) =
      if op false true then ofBits v else 0 := by
    induction v with
    | nil => simp [ofBits, bitwiseZip]
    | cons b v ih =>
      rw [ZipTransducer.run_nil_cons]
      change Nat.bit (b && op false true) (ofBits ((bitwiseZip op).run () [] v)) = _
      rw [ih]
      cases op false true <;> simp [ofBits]
  have right (u : List Bool) : ofBits ((bitwiseZip op).run () u []) =
      if op true false then ofBits u else 0 := by
    induction u with
    | nil => simp [ofBits, bitwiseZip]
    | cons a u ih =>
      rw [ZipTransducer.run_cons_nil]
      change Nat.bit (a && op true false) (ofBits ((bitwiseZip op).run () u [])) = _
      rw [ih]
      cases op true false <;> simp [ofBits]
  induction m using Nat.binaryRec' generalizing n with
  | zero => rw [Nat.bitwise_zero_left, Nat.zero_bits, left, ofBits, Nat.foldr_bit_bits]
  | bit a m hm ih =>
    induction n using Nat.binaryRec' with
    | zero => rw [Nat.bitwise_zero_right, Nat.zero_bits, right, ofBits, Nat.foldr_bit_bits]
    | bit b n hn _ =>
      rw [Nat.bits_append_bit _ _ hm, Nat.bits_append_bit _ _ hn, ZipTransducer.run_cons_cons,
        Nat.bitwise_bit' _ _ _ _ hm hn]
      exact congrArg (Nat.bit (op a b)) (ih n)

/-- Any binary Boolean operation gives a linear-time natural-number bitwise operation. -/
theorem natBitwise (op : Bool → Bool → Bool) :
    ComputableInDegree (fun p : ℕ × ℕ => Nat.bitwise op p.1 p.2)
      (encProd encNat encNat) encNat 1 1 := by
  have hraw := (bitwiseZip op).computableInDegree
    (f := fun p : ℕ × ℕ => (bitwiseZip op).run () p.1.bits p.2.bits)
    (enc₁ := encNat) (enc₂ := encNat) (encOut := encBits) (fun _ => rfl)
  have hnormalize := ComputableInOWithOutput.bitsToNat.computableInDegree (d := 1) (e := 1)
    DegreeBounded.self DegreeBounded.self le_rfl
  refine ((hnormalize.comp hraw).mono (d' := 1) (e' := 1)).of_enc_eq fun p => ?_
  change encNat (Nat.bitwise op p.1 p.2) =
    encNat (ofBits ((bitwiseZip op).run () p.1.bits p.2.bits))
  rw [bitwiseZip_value]

/-- Bitwise conjunction has linear time and output length. -/
theorem natAnd :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 &&& p.2) (encProd encNat encNat) encNat 1 1 :=
  (natBitwise and).of_enc_eq fun p =>
    congrArg encNat <| Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_bitwise rfl, Nat.testBit_and]

/-- Bitwise XOR has linear time and output length. -/
theorem natXor :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 ^^^ p.2) (encProd encNat encNat) encNat 1 1 :=
  (natBitwise xor).of_enc_eq fun p =>
    congrArg encNat <| Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_bitwise rfl, Nat.testBit_xor]

/-- Convert a unary input to binary in linear time and space. -/
theorem unaryToNat : ComputableInDegree (fun n : ℕ => n) encUnary encNat 1 1 :=
  ComputableInOWithOutput.unaryToNat.computableInDegree
    ⟨1, fun _ => by simp [encUnary_apply]⟩ ⟨1, fun _ => by simp [encUnary_apply]⟩ le_rfl

/-- Compare in binary before writing the smaller number in unary. -/
theorem binaryMinUnary :
    ComputableInDegree (fun p : ℕ × ℕ => min p.1 p.2)
      (encProd encUnary encNat) encUnary 1 1 := by
  have hl : ComputableInDegree (fun p : ℕ × ℕ => p.1) (encProd encUnary encNat) encNat 1 1 :=
    (unaryToNat.comp (fst encUnary encNat)).mono
  have hr := snd encUnary encNat
  have hc := natLt.comp (hl.prod hr)
  have hm : ComputableInDegree (fun p : ℕ × ℕ => min p.1 p.2)
      (encProd encUnary encNat) encNat 1 1 := by
    refine (hc.ite (hl.restrict _) (hr.restrict _)).of_enc_eq fun p => ?_
    dsimp only [Function.comp_def]
    by_cases h : p.1 < p.2
    · simp [h, min_eq_left h.le]
    · simp [h, min_eq_right (le_of_not_gt h)]
  have hb : DegreeBounded (fun p => (encProd encUnary encNat p).length)
      (fun p => (encProd encUnary encNat p).length + min p.1 p.2) 1 := by
    refine ⟨2, fun p => ?_⟩
    have h : p.1 ≤ (encProd encUnary encNat p).length := by enc_len [encUnary_apply]
    simp only [pow_one]
    omega
  exact (ComputableInOWithOutput.natToUnary.comp hm.inO_one).computableInDegree hb hb le_rfl

private theorem natBitsLinear : ComputableInDegree Nat.bits encNat encBits 1 1 :=
  of_eq fun _ => rfl

/-- Right shift is linear by using the dividend's bit length as the unary cut cap. -/
theorem natShiftRight :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 >>> p.2) (encProd encNat encNat) encNat 1 1 := by
  have hx := natBitsLinear.comp (fst encNat encNat)
  have hsize : ComputableInDegree List.length encBits encUnary 1 1 :=
    ComputableInOWithOutput.lengthUnary.computableInDegree
      DegreeBounded.self DegreeBounded.self le_rfl
  have hcap := binaryMinUnary.comp ((hsize.comp hx).prod (snd encNat encNat))
  refine ((bitsDrop.comp (hx.prod hcap)).mono (d' := 1) (e' := 1)).of_enc_eq fun p => ?_
  change (p.1 >>> p.2).bits = p.1.bits.drop (min p.1.bits.length p.2)
  rw [Nat.bits_shiftRight, Nat.min_comm]
  exact List.drop_eq_drop_min

end Turing.MultiTapeTM.ComputableInDegree
