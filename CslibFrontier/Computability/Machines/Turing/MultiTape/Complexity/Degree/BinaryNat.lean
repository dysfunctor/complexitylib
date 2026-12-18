/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Degree certificates for binary natural arithmetic and decoding

This low-fan-out module provides `ComputableInDegree` certificates for binary natural operations:
MSB decoding (`Cslib.BitString.binaryValue`), re-exported shift-and-subtract binary
division/remainder (`binary_divMod`, `binary_mod`), and polynomial-time binary comparison against a
power of two (`binary_lt_two_pow'`).

## Main results

* `Turing.MultiTapeTM.ComputableInDegree.binaryValue`: degree-`(1, 1)` MSB decoding.
* `Turing.MultiTapeTM.ComputableInPolyTime.binary_lt_two_pow'`: polynomial-time `v < 2 ^ w` on
  binary naturals.
-/

public section

namespace Turing.MultiTapeTM

namespace ComputableInDegree

private theorem bitsToNat : ComputableInDegree ofBits encBits encNat 1 1 :=
  ComputableInOWithOutput.bitsToNat.computableInDegree
    ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl

/-- Decode arbitrary most-significant-first bit words to binary naturals with degree `(1, 1)`. -/
theorem binaryValue : ComputableInDegree Cslib.BitString.binaryValue encBits encNat 1 1 :=
  (bitsToNat.comp bitsReverse).of_enc_eq fun w => by
    simp only [Function.comp_apply, ofBits_eq_lsbValue,
      Cslib.BitString.lsbValue_eq_binaryValue_reverse, List.reverse_reverse]

end ComputableInDegree

namespace ComputableInPolyTime

/-- Polynomial-time predicate `decide (v a < 2 ^ w a)` on binary-encoded naturals. -/
theorem binary_lt_two_pow' {α : Type} {encIn : α ↪ List Bool} {w v : α → ℕ}
    (hw : ComputableInPolyTime w encIn encNat) (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun a => decide (v a < 2 ^ w a)) encIn encBool :=
  (binary_le' (unary_to_binary.comp (binary_size.comp hv)) hw).of_enc_eq fun _ =>
    congrArg encBool (by
      dsimp only [Function.comp_apply]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Nat.size_le])

end ComputableInPolyTime

end Turing.MultiTapeTM
