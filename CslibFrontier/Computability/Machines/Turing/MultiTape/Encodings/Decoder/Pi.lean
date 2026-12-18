/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-!
# Total decoding for fixed finite tables

`Turing.MultiTapeTM.Decoder.pi` splits a word into its framed entries with `frames` and decodes
each fixed index slot with the supplied entry decoder, defaulting missing frames to `[]` so
decoding is total even on malformed words.

## Main definitions

* `Turing.MultiTapeTM.Decoder.pi`: total decoding for `encPi`.
-/

public section

namespace Turing.MultiTapeTM.Decoder

/-- Decode a fixed finite table encoded with `encPi` by splitting the word into framed entries
and decoding each index's frame with `D`, defaulting missing frames to `[]`. -/
noncomputable def pi {Index Value : Type} [Fintype Index] {enc : Value ↪ List Bool}
    (D : Decoder enc) : Decoder (encPi (Index := Index) enc) where
  decode w i := D.decode ((frames w).getD (Fintype.equivFin Index i).val [])
  decode_enc f := by
    funext i
    rw [encPi_apply, frames_encList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_ofFn]
    simp only [(Fintype.equivFin Index i).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply,
      Option.map_some, Option.getD_some, D.decode_enc]
  computable := by
    refine (ComputableInPolyTime.pi fun i => D.computableInPolyTime.comp
      ((ComputableInPolyTime.listGetD (encA := encBits) []).comp
        (computableInPolyTime_frames.prod
          (ComputableInPolyTime.const (Fintype.equivFin Index i).val)))).exists_degree

end Turing.MultiTapeTM.Decoder
