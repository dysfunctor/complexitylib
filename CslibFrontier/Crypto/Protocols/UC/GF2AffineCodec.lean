/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

/-!
# Shared Binary Encoding for Augmented `𝔽₂` Equation Lists

Provides the shared framed binary encoding `encGF2AffineEqs` for word-level augmented `𝔽₂`
linear equation lists `List (List Bool × Bool)`, reused across `HCom.LinearSolve` and
`StringOT.SimWord.LinAlgPolyTime` (#1212).

## Main definitions

* `Cslib.Crypto.Protocols.UC.encGF2AffineEqs`: framed list (`encList`) of `(row, rhs)` pairs,
  pairing raw bit-list coefficient rows (`encBits`) with Boolean right-hand sides (`encBool`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-- Encoding of word-level `𝔽₂` linear equation lists as a framed list (`encList`) of pairs,
each pairing a framed raw-bit coefficient row (`encBits`) with an unframed Boolean right-hand
side (`encBool`). -/
abbrev encGF2AffineEqs : List (List Bool × Bool) ↪ List Bool :=
  encList (encProd encBits encBool)

/-! ### Checked layout pins -/

private example (eqs : List (List Bool × Bool)) :
    encGF2AffineEqs eqs = encList (encProd encBits encBool) eqs ∧
      encGF2AffineEqs [([true, false], true), ([], false)] =
        [true, true, true, true, true, true, true, false, true, false, true, true, false, true,
          false, true, false, false] :=
  ⟨rfl, by decide⟩

end Cslib.Crypto.Protocols.UC
