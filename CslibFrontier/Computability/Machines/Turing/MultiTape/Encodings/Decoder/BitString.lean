/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Total fixed-width bit-string decoding

A raw fixed-width bit string `Cslib.BitString k = Fin k → Bool` is read from its first `k`
positions, padding short words with `false` and ignoring trailing bits beyond index `k`.

## Main definitions

* `Turing.MultiTapeTM.Decoder.bitString`: total polynomial-time decoder for `encBitString k`.
-/

public section

namespace Turing.MultiTapeTM.Decoder

/-- Decode fixed-width bit strings `BitString k` under `encBitString k` by reading the first `k`
bits and defaulting missing positions to `false`. -/
@[expose] def bitString (k : ℕ) : Decoder (encBitString k) where
  decode := Cslib.BitString.ofList k
  decode_enc := Cslib.BitString.ofList_ofFn
  computable := by
    have h : ComputableInPolyTime (fun w : List Bool => List.ofFn (Cslib.BitString.ofList k w))
        encBits encBits :=
      ((ComputableInPolyTime.id'.bitsAppend
          (ComputableInPolyTime.const (List.replicate k false))).bitsTakeWithInput
        (ComputableInPolyTime.const k)).of_enc_eq (Cslib.BitString.ofFn_ofList_eq_take k)
    exact (h.of_enc_eq fun _ => rfl).exists_degree

end Turing.MultiTapeTM.Decoder
